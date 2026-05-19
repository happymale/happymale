// B2CMain.cpp
#include <iostream>
#include <map>
#include <vector>
#include <unordered_map>
#include <stack>
#include "antlr4-runtime.h"
#include "antlr4-cpp/BBaseVisitor.h"
#include "antlr4-cpp/BLexer.h"
#include "antlr4-cpp/BParser.h"

using namespace std;
using namespace antlr4;
using namespace antlr4::tree;

enum Types {tyAUTO, tyINT, tyDOUBLE, tySTRING, tyBOOL, tyCHAR, tyFUNCTION, tyVOID};
string mnemonicTypes[] = {"auto", "int", "double", "string", "bool", "char", "function", "void"};

struct SymbolAttributes {
   Types type; // int, double, bool, char, string, function --- auto if unknown yet

   // if type == "function"
   vector<Types> retArgTypes; // first element is a return_type
};

class SymbolTable {
private:
    map<string, SymbolAttributes> table;  // symbol-name: string, symbol-typeInfo: SymbolAttributes

public:
    // Add a new symbol 
    void addSymbol(const string& name, const SymbolAttributes& attributes) {
		table[name] = attributes; 
    }

    // Check if a symbol exists
    bool symbolExists(const string& name) const {
        return table.find(name) != table.end();
    }

    // Get attributes of a symbol
    SymbolAttributes getSymbolAttributes(const string& name) const {
        if (symbolExists(name)) {
            return table.at(name);
        } else {
            cout << "Error: Symbol " << name << " not found" << endl;
			exit(-1);
        }
    }

    // Remove a symbol from the table
    void removeSymbol(const string& name) {
        table.erase(name);
    }

    // Print all symbols in the table (for debugging purposes)
    void printSymbols() const {
        for (const auto& pair : table) {
            cout << "(name) " << pair.first << ", (type) " << mnemonicTypes[pair.second.type];
			if (pair.second.type == tyFUNCTION) {
				cout << "| ";
				int n = pair.second.retArgTypes.size();
				if (n > 0) {
					cout << mnemonicTypes[pair.second.retArgTypes[0]] << "("; // return type
				}
				for (int i = 1; i < n-1; i++)
					cout << mnemonicTypes[pair.second.retArgTypes[i]] << ", ";
				if (n > 1) {
					cout << mnemonicTypes[pair.second.retArgTypes[n-1]]; // last arg type
				}
				cout << ")";
			} 
	    	cout << endl;
        }
    }
	void checkAutoTypes(const string& scopeName) const {
		for (const auto& pair : table) {
			const string& symbolName = pair.first;
			const SymbolAttributes& attr = pair.second;
			if (attr.type == tyAUTO) {
				cout << "[ERROR] undefined type for symbol " << symbolName
					 << " in scope " << scopeName << endl;
				exit(-1);
			}
			if (attr.type == tyFUNCTION) {
				for (int i = 0; i < attr.retArgTypes.size(); i++) {
					if (attr.retArgTypes[i] == tyAUTO) {
						cout << "[ERROR] undefined type for function " << symbolName
							 << " in scope " << scopeName << endl;
						exit(-1);
					}
				}
			}
		}
	}
	int update_symbol_type(const string& name, Types newType) {
		if (symbolExists(name)) {
			Types oldType = table[name].type;
			if (oldType == tyAUTO) {
				if(newType == tyAUTO) return 0; // no update
				table[name].type = newType;
				return 1;
			} else if (oldType != newType) {
				return -2; // type conflict error
			}
			return 0;
		} else {
			return -1;
		}
	}
	int update_symbol_retArgTypes(const string& name, const Types& retType){
		if (symbolExists(name)) {
			if (table[name].type != tyFUNCTION) return -2;
			if (table[name].retArgTypes[0] == tyAUTO) {
				if(retType == tyAUTO) return 0;
				table[name].retArgTypes[0] = retType;
				return 1;
			} else if (table[name].retArgTypes[0] != retType) {
				return -2; // type conflict error
			}
			return 0;
		} else {
			return -1;
		}
	}
		int update_symbol_ArgTypes(const string& name, const Types& argType, int index){
		if (symbolExists(name)) {
			if (table[name].type != tyFUNCTION) return -2;
			if (table[name].retArgTypes[index] == tyAUTO) {
				if(argType == tyAUTO) return 0;
				table[name].retArgTypes[index] = argType;
				return 1;
			} else if (table[name].retArgTypes[index] != argType) {
				return -2; // type conflict error
			}
			return 0;
		} else {
			return -1;
		}
	}
};



/*
 * STEP 1. build symbol table
 */
const string _GlobalFuncName_ = "$_global_$";
vector<string> funcNames;
// collection of per-function symbol tables accessed by function name
// symbol table in global scope can be accessed with special name defined in _GlobalFuncName_
unordered_map<string, SymbolTable*> symTabs;
unordered_map<string, bool> declaredFunctions; 
unordered_map<string, bool> definedFunctions; 
unordered_map<string, vector<string>> funcParams;
class SymbolTableVisitor : public BBaseVisitor {
private:
   int scopeLevel;
   string curFuncName;
   unordered_map<string, int> nestedBlockCount; // to distinguish nested blocks with same level (e.g., if-else)
public:
	// Building symbol tables by visiting tree
	
	any visitProgram(BParser::ProgramContext *ctx) override {
		scopeLevel = 0; // global scope	
			
		// prepare symbol table for global scope
		SymbolTable* globalSymTab = new SymbolTable();
		curFuncName = _GlobalFuncName_;
    	symTabs[curFuncName] = globalSymTab;
		funcNames.push_back(_GlobalFuncName_);
		// visit children
    	for (int i=0; i< ctx->children.size(); i++) {
    		visit(ctx->children[i]);
			curFuncName = _GlobalFuncName_;
    	}

		// print all symbol tables
		for (auto& fuc_name : funcNames) {
	    	cout << "--- Symbol Table --- " << fuc_name << endl; 
	    	symTabs[fuc_name]->printSymbols();					 
			cout << "";
		}

    	return nullptr;
	}

	any visitFuncdef(BParser::FuncdefContext *ctx) override {

		if(definedFunctions.find(ctx->name(0)->getText()) != definedFunctions.end()) {
			cout << "[ERROR] function " << ctx->name(0)->getText() << " is already defined in Line " << ctx->getStart()->getLine() << endl;
			exit(-1); // error
		}
		definedFunctions[ctx->name(0)->getText()] = true; // mark function as defined
		SymbolTable *stab = symTabs[curFuncName];
		vector<Types> RAtypes;
		RAtypes.push_back(tyAUTO); 
		for(int i=1; i < ctx->AUTO().size(); i++) { 
			RAtypes.push_back(tyAUTO); 
		}
		stab->addSymbol(ctx->name(0)->getText(), {tyFUNCTION, RAtypes}); 
		
		
		string FuncName = ctx->name(0)->getText();
		curFuncName = FuncName;

		if (symTabs.find(FuncName) == symTabs.end()) {
			symTabs[FuncName] = new SymbolTable();
			funcNames.push_back(FuncName);
		}
		
		for(int i=1; i < ctx->name().size(); i++) { 
			string paramName = ctx->name(i)->getText();
			if(symTabs[curFuncName]->symbolExists(paramName)) {
				cout << "[ERROR] parameter " << paramName << " is already defined in Line " << ctx->getStart()->getLine() << endl;
				exit(-1);
			}
			symTabs[curFuncName]->addSymbol(paramName, {tyAUTO}); 
			funcParams[FuncName].push_back(paramName);
			stab->getSymbolAttributes(FuncName).retArgTypes[i] = tyAUTO;
		}

		for (int i=0; i< ctx->children.size(); i++) {
    		visit(ctx->children[i]);
			curFuncName = FuncName;
    	}

		
		return nullptr;
	}

    any visitDeclstmt(BParser::DeclstmtContext *ctx) override {


		if(declaredFunctions.find(ctx->name()->getText()) != declaredFunctions.end() || definedFunctions.find(ctx->name()->getText()) != definedFunctions.end()) {
			cout << "[ERROR] function " << ctx->name()->getText() << " is already defined in Line " << ctx->getStart()->getLine() << endl;
			exit(-1); // error
		}
		declaredFunctions[ctx->name()->getText()] = true; 
		SymbolTable *stab = symTabs[curFuncName];
		vector<Types> RAtypes;
		RAtypes.push_back(tyAUTO); 
		for(int i=1; i < ctx->AUTO().size(); i++) { 
			RAtypes.push_back(tyAUTO); 
		}
		stab->addSymbol(ctx->name()->getText(), {tyFUNCTION, RAtypes}); 


		for (int i=0; i< ctx->children.size(); i++) {
    		visit(ctx->children[i]);
    	}

        return nullptr;
	}

	



    any visitAutostmt(BParser::AutostmtContext *ctx) override {
		SymbolTable *stab = symTabs[curFuncName];


		for (int i=0, j=0; i < ctx->name().size(); i++) {
			
			string varName = ctx->name(i)->getText();
			enum Types varType = tyAUTO;				

			if(stab->symbolExists(varName)) {
				cout << "[ERROR] variable " << varName << " is already defined in Line " << ctx->getStart()->getLine() << endl;
				exit(-1); 
			}

			int idx_assn = 1 + i*2 + j*2 + 1;  // auto name (= const)?, name (= const)?, ...
			if (ctx->children[idx_assn]->getText().compare("=") == 0) { 
				if (ctx->constant(j)) {  
					varType = any_cast<Types>( visit(ctx->constant(j)) );   // returns init constant type
					j++;
				}
			}

			stab->addSymbol(varName, {varType});
		}
    	return nullptr;
    }

    any visitConstant(BParser::ConstantContext *ctx) override {
        
		if (ctx->INT()) return tyINT;
		else if (ctx->REAL()) return tyDOUBLE;
		else if (ctx->STRING()) return tySTRING;
		else if (ctx->BOOL()) return tyBOOL;
		else if (ctx->CHAR()) return tyCHAR;

		cout << "[ERROR] unrecognizable constant is used for initialization: " << ctx->children[0]->getText() << endl;
		exit(-1);
        return nullptr;
    }

	any visitBlockstmt(BParser::BlockstmtContext *ctx) override {
		scopeLevel++;
		string blockName;
		string parentScope = curFuncName;
		if(nestedBlockCount.find(curFuncName) == nestedBlockCount.end()) {
			nestedBlockCount[curFuncName] = 0;
		}
		else {
			nestedBlockCount[curFuncName]++;
		}

		if (scopeLevel == 1) blockName = curFuncName; 
		else if (scopeLevel == 2) blockName = curFuncName + "_$" + to_string(nestedBlockCount[curFuncName]); 
		else blockName = curFuncName + "_" + to_string(nestedBlockCount[curFuncName]+1); 
		
		curFuncName = blockName;
		
		
		if (symTabs.find(blockName) == symTabs.end()) {
			SymbolTable* blockSymTab = new SymbolTable();
			symTabs[curFuncName] = blockSymTab;
			funcNames.push_back(blockName);
		}
		

		for (int i=0; i< ctx->children.size(); i++) {
			visit(ctx->children[i]);
			curFuncName = blockName;
		}
		scopeLevel--; 
		curFuncName = parentScope;
		return nullptr;
	}
};

/*
 * STEP 2. infer type
 */   
class TypeAnalysisVisitor : public BBaseVisitor {
public:
	   // infer types for 'auto' variables and functions
	   // ...
		int scopeLevel = 0;
		string curFuncName = _GlobalFuncName_;
		string realFuncName = _GlobalFuncName_;
		vector<string> scopeStack; // to keep track of current scope for type inference
		unordered_map<string, int> nestedBlockCount; // to distinguish nested blocks with same level (e.g., if-else)
		bool isfinal = false;
		bool ischanged = false;
		SymbolTable* findSymbolTable(const string& name) {
			for (int i = scopeStack.size() - 1; i >= 0; --i) {
				string scope = scopeStack[i];
				if (symTabs[scope]->symbolExists(name)) {
					return symTabs[scope];
				}
			}

			if (symTabs[_GlobalFuncName_]->symbolExists(name)) {
				return symTabs[_GlobalFuncName_];
			}

			return nullptr;
		}

		any visitProgram(BParser::ProgramContext *ctx) override {
			scopeStack.push_back(_GlobalFuncName_);
			for (int i=0; i< ctx->children.size(); i++) {
				visit(ctx->children[i]);
			}
			scopeStack.pop_back();
			if(isfinal) {
				// print all symbol tables
				
				for (auto& fuc_name : funcNames) {
					
					cout << "--- Symbol Table --- " << fuc_name << endl; 
					symTabs[fuc_name]->printSymbols();					 
					cout << "";
					symTabs[fuc_name]->checkAutoTypes(fuc_name);
				}
				
			}


			

			return nullptr;
		}

		any visitFuncdef(BParser::FuncdefContext *ctx) override {
			string prevFuncName = curFuncName;
			string prevRealFuncName = realFuncName;
			string FuncName = ctx->name(0)->getText();
			curFuncName = FuncName;
			realFuncName = FuncName;

			scopeStack.push_back(FuncName);
			visit(ctx->blockstmt());
			scopeStack.pop_back();

			curFuncName = prevFuncName;
			realFuncName = prevRealFuncName;
			SymbolTable* stab = findSymbolTable(FuncName);
			if (stab == nullptr) {
				cout << "[ERROR] function " << FuncName << " is not declared in Line " << ctx->getStart()->getLine() << endl;
				exit(-1); // error
			}else if(stab->getSymbolAttributes(FuncName).retArgTypes[0] == tyAUTO) {
				if (isfinal) {
					stab->update_symbol_retArgTypes(FuncName, tyVOID);
				}
			}
			return nullptr;
		}

		any visitBlockstmt(BParser::BlockstmtContext *ctx) override {
			scopeLevel++;
			string blockName;
			string parentScope = curFuncName;

			if(nestedBlockCount.find(curFuncName) == nestedBlockCount.end()) {
				nestedBlockCount[curFuncName] = 0;
			}
			else {
				nestedBlockCount[curFuncName]++;
			}

			if (scopeLevel == 1) blockName = curFuncName;
			else if (scopeLevel == 2) blockName = curFuncName + "_$" + to_string(nestedBlockCount[curFuncName]);
			else blockName = curFuncName + "_" + to_string(nestedBlockCount[curFuncName]+1);

			curFuncName = blockName;

			if(scopeLevel > 1) {
				scopeStack.push_back(blockName);
			}

			for (auto stmt : ctx->statement()) {
				visit(stmt);
				curFuncName = blockName;
			}

			if(scopeLevel > 1) {
				scopeStack.pop_back();
			}

			scopeLevel--;
			curFuncName = parentScope;
			return nullptr;
		}
		any visitIfstmt(BParser::IfstmtContext *ctx) override {
			Types condType = any_cast<Types>(visit(ctx->expr()));
			if (condType != tyBOOL && isfinal) {
				cout << "[ERROR] condition expression for if statement is not boolean in Line " << ctx->getStart()->getLine() << endl;
				exit(-1); // error
			}
			visit(ctx->statement(0));
			if (ctx->ELSE()) {
				visit(ctx->statement(1));
			}
			return nullptr;
		}

		any visitWhilestmt(BParser::WhilestmtContext *ctx) override {
			Types condType = any_cast<Types>(visit(ctx->expr()));
			if (condType != tyBOOL && isfinal) {
				cout << "[ERROR] condition expression for while statement is not boolean in Line " << ctx->getStart()->getLine() << endl;
				exit(-1); // error
			}
			visit(ctx->statement());
			return nullptr;
		}

	    any visitExpressionstmt(BParser::ExpressionstmtContext *ctx) override {
			for (int i=0; i< ctx->children.size(); i++) {
				visit(ctx->children[i]);
			}
	        return nullptr;
	    }
		any visitExpression(BParser::ExpressionContext *ctx) override {
			Types rhs = any_cast<Types>(visit(ctx->expr()));
			if(ctx ->ASSN()){
				string lhs = ctx->name()->getText();
				SymbolTable* stab = findSymbolTable(lhs);
				if (stab == nullptr) {
					cout << "[ERROR] variable " << lhs << " is not declared in Line " << ctx->getStart()->getLine() << endl;
					exit(-1); // error
				}
				int res = stab->update_symbol_type(lhs, rhs);
				if(res >= 1) {
					ischanged = true;
				}
				if (res == -2) {
					cout << "[ERROR] type conflict for variable " << lhs << " in Line " << ctx->getStart()->getLine() << endl;
					exit(-1); // error
				}
			}
			return rhs;
		}

		any visitExpr(BParser::ExprContext *ctx) override {
			// unary operator
			if(ctx->atom()) {
				Types atomType = any_cast<Types>(visit(ctx->atom()));
				return atomType;
			}
			// binary operator
			else if (ctx->MUL() || ctx->DIV() || ctx->PLUS() || ctx->MINUS() || 
					ctx->GT() || ctx->GTE() || ctx->LT() || ctx->LTE() || ctx->EQ() || ctx->NEQ() ||
					ctx->AND() || ctx->OR() ) {
				Types leftType = any_cast<Types>(visit(ctx->expr(0)));
				Types rightType = any_cast<Types>(visit(ctx->expr(1)));
				
				if (leftType == tyAUTO && rightType != tyAUTO) {
					leftType = rightType;
				}
				else if (rightType == tyAUTO && leftType != tyAUTO) {
					rightType = leftType;
  				}

				if(leftType == tyAUTO && rightType == tyAUTO){
					return tyAUTO;
				}
				else if(leftType !=rightType) {
					cout << "[ERROR] type conflict for binary operator " << ctx->children[1]->getText() << " in Line " << ctx->getStart()->getLine() << endl;
					exit(-1); // error
				}
				else{
					if(ctx->MUL() || ctx->DIV() || ctx->PLUS() || ctx->MINUS()){
						return leftType;
					}else if(ctx->AND() || ctx->OR()){
						if(leftType != tyBOOL) {
							if(!isfinal) {
								return tyBOOL;
							}
							cout << "[ERROR] type conflict for binary operator " << ctx->children[1]->getText() << " in Line " << ctx->getStart()->getLine() << endl;
							exit(-1); // error
						}
						else return tyBOOL;
					}else{
						return tyBOOL;
					}
					
				}
			}
			// ternary operator
			else if (ctx->QUEST()) {
				Types leftType = any_cast<Types>(visit(ctx->expr(0)));
				Types midType = any_cast<Types>(visit(ctx->expr(1)));
				Types rightType = any_cast<Types>(visit(ctx->expr(2)));
				if (leftType != tyBOOL) {
					cout << "[ERROR] type conflict for condition expression in ternary operator in Line " << ctx->getStart()->getLine() << endl;
					exit(-1); // error
				}else if (midType == tyAUTO || rightType == tyAUTO){
					return tyAUTO;
				}else if(midType !=rightType) {
					cout << "[ERROR] type conflict for binary operator " << ctx->children[1]->getText() << " in Line " << ctx->getStart()->getLine() << endl;
					exit(-1); // error
				}
				else {
					return midType;
				}
				
			}
			else {
				int lineNum = ctx->getStart()->getLine();
				cout << "[ERROR] unrecognized expression operator " << ctx->children[1]->getText() << " in Line " << lineNum << endl;
				exit(-1); // error
			}	
			return nullptr;
		}
		any visitAtom(BParser::AtomContext *ctx) override {
			if(ctx->expression()){
				return visit(ctx->expression());
			}
			if(ctx->funcinvocation()){
				return visit(ctx->funcinvocation());
			}
			if(ctx->name()){
				return visit(ctx->name());
			}
			if (ctx->constant()){
				return visit(ctx->constant());
			}
			return tyAUTO;
			
		}
		any visitConstant(BParser::ConstantContext *ctx) override {
			
			if (ctx->INT()) return tyINT;
			else if (ctx->REAL()) return tyDOUBLE;
			else if (ctx->STRING()) return tySTRING;
			else if (ctx->BOOL()) return tyBOOL;
			else if (ctx->CHAR()) return tyCHAR;

			cout << "[ERROR] unrecognizable constant is used for initialization: " << ctx->children[0]->getText() << endl;
			exit(-1);
			return nullptr;
		}
		any visitFuncinvocation(BParser::FuncinvocationContext *ctx) override {
			string funcName = ctx->name()->getText();
			SymbolTable* stab = findSymbolTable(funcName);
			if (stab == nullptr) {
				return tyAUTO;
			}
			if (stab->getSymbolAttributes(funcName).retArgTypes.size() != ctx->expr().size() + 1) {
				cout << "[ERROR] number of parameters for function " << funcName
					<< " mismatch in Line " << ctx->getStart()->getLine() << endl;
				exit(-1);
			}
			

			for(int i = 0 ; i < ctx->expr().size(); i++) {
				Types argType = any_cast<Types>(visit(ctx->expr(i)));
				int res = stab->update_symbol_ArgTypes(funcName, argType, i+1);
				if (res == -2) {
					cout << "[ERROR] type conflict for function " << funcName << " in Line " << ctx->getStart()->getLine() << endl;
					exit(-1);
				}
				if(res == 1) {
					ischanged = true;
				}
				if(symTabs.find(funcName) == symTabs.end()) {
					cout << "[ERROR] function " << funcName << " is not defined in Line " << ctx->getStart()->getLine() << endl;
					exit(-1); // error
				}
				if(i<funcParams[funcName].size()) {
					res = symTabs[funcName]->update_symbol_type(funcParams[funcName][i], argType);
				}
				
				if (res == -2) {
					cout << "[ERROR] type conflict for function " << funcName << " in Line " << ctx->getStart()->getLine() << endl;
					exit(-1);
				}
				if(res == 1) {
					ischanged = true;
				}

			}
			return stab->getSymbolAttributes(funcName).retArgTypes[0];
		}
		any visitName(BParser::NameContext *ctx) override {
			if (ctx->NAME()) {
				string varName = ctx->NAME()->getText();
				SymbolTable* stab = findSymbolTable(varName);
				if (stab == nullptr) {
					cout << "[ERROR] variable " << varName << " is not declared in Line " << ctx->getStart()->getLine() << endl;
					exit(-1); // error
				}
				return stab->getSymbolAttributes(varName).type;
			}
			return nullptr;
		}
		any visitReturnstmt(BParser::ReturnstmtContext *ctx) override {
			string scope_name = realFuncName;
			if (ctx->expression()) {
				Types retType = any_cast<Types>(visit(ctx->expression()));
				SymbolTable* stab = findSymbolTable(scope_name);
				if (stab == nullptr) {
					cout << "[ERROR] function " << scope_name << " is not declared in Line " << ctx->getStart()->getLine() << endl;
					exit(-1); // error
				}
				int res = stab->update_symbol_retArgTypes(scope_name, retType);
				if (res == -2) {
					cout << "[ERROR] type conflict for function " << scope_name << " in Line " << ctx->getStart()->getLine() << endl;
					exit(-1); // error
				}
				if(res == 1) {
					ischanged = true;
				}
			}else{
				SymbolTable* stab = findSymbolTable(scope_name);
				if (stab == nullptr) {
					cout << "[ERROR] function " << scope_name << " is not declared in Line " << ctx->getStart()->getLine() << endl;
					exit(-1); // error
				}
				int res = stab->update_symbol_retArgTypes(scope_name, tyVOID);
				if (res == -2) {
					cout << "[ERROR] type conflict for function " << scope_name << " in Line " << ctx->getStart()->getLine() << endl;
					exit(-1); // error
				}
				if(res == 1) {
					ischanged = true;
				}
			}
	        return nullptr;
	    }
	};
	/*
	 * STEP 3. print code
	 */
	class PrintTreeVisitor : public BBaseVisitor {
	public:
		int scopeLevel = 0;
		string curFuncName = _GlobalFuncName_;
		string realFuncName = _GlobalFuncName_;
		vector<string> scopeStack; // to keep track of current scope for type inference
		unordered_map<string, int> nestedBlockCount; // to distinguish nested blocks with same level (e.g., if-else)

		SymbolTable* findSymbolTable(const string& name) {
			for (int i = scopeStack.size() - 1; i >= 0; --i) {
				string scope = scopeStack[i];
				if (symTabs[scope]->symbolExists(name)) {
					return symTabs[scope];
				}
			}

			if (symTabs[_GlobalFuncName_]->symbolExists(name)) {
				return symTabs[_GlobalFuncName_];
			}

			return nullptr;
		}

		string typeName(Types type) {
			return mnemonicTypes[type];
		}

	    any visitProgram(BParser::ProgramContext *ctx) override {
	    	// Perform some actions when visiting the program
			scopeStack.push_back(_GlobalFuncName_);
	    	for (int i=0; i< ctx->children.size(); i++) {
	      	    visit(ctx->children[i]);
	    	}
			scopeStack.pop_back();
	    	return nullptr;
	    }
    
    any visitDirective(BParser::DirectiveContext *ctx) override {
		cout << ctx->SHARP_DIRECTIVE()->getText();
		cout << endl;
        return nullptr;
    }

    any visitDefinition(BParser::DefinitionContext *ctx) override {
		visit(ctx->children[0]);
        return nullptr;
    }

	    any visitFuncdef(BParser::FuncdefContext *ctx) override {
		// Handle function definition
        string functionName = ctx->name(0)->getText();
		string prevFuncName = curFuncName;
		string prevRealFuncName = realFuncName;
		curFuncName = functionName;
		realFuncName = functionName;
		scopeStack.push_back(functionName);
		SymbolTable *stab = findSymbolTable(functionName);
		Types varType = stab->getSymbolAttributes(functionName).retArgTypes[0];
		cout << typeName(varType) << " " << functionName << "(" ;
        // You can retrieve and visit the parameter list using ctx->name(i)
		for (int i=1; i < ctx->name().size(); i++) {
			if (i != 1) cout << ", ";
			varType = stab->getSymbolAttributes(functionName).retArgTypes[i];
			cout << typeName(varType) << " " << ctx->name(i)->getText();		
		}
		cout << ")";

		// visit blockstmt
		visit(ctx->blockstmt());
		scopeStack.pop_back();
		curFuncName = prevFuncName;
		realFuncName = prevRealFuncName;
        return nullptr;
    }

    any visitStatement(BParser::StatementContext *ctx) override {
		visit(ctx->children[0]);
        return nullptr;
    }

    any visitAutostmt(BParser::AutostmtContext *ctx) override {
    	// You can retrieve the variable names and constants using ctx->name(i) and ctx->constant(i)
		
		
		for (int i=0, j=0; i < ctx->name().size(); i++) {
			string varName = ctx->name(i)->getText();
			SymbolTable* stab = findSymbolTable(varName);
			Types varType = stab->getSymbolAttributes(varName).type;

			cout << typeName(varType) <<" ";
			cout << ctx->name(i)->getText();

			int idx_assn = 1 + i*2 + j*2 + 1;  // auto name (= const)?, name (= const)?, ...
			if (ctx->children[idx_assn]->getText().compare("=") == 0) { 
				if (ctx->constant(j)) {
					cout << " = ";    
					visit(ctx->constant(j));
					j++;
				}
			}
			cout << ";" << endl;
		}

    	return nullptr;
    }

    any visitDeclstmt(BParser::DeclstmtContext *ctx) override {
		// Handle function declaration
        string functionName = ctx->name()->getText();
		SymbolTable *stab = findSymbolTable(functionName);
		Types varType = stab->getSymbolAttributes(functionName).retArgTypes[0];
		cout << typeName(varType) << " " << functionName << "(" ;
        
		// You can retrieve and visit the parameter type list
		for (int i=1; i < ctx->AUTO().size(); i++) {
			varType = stab->getSymbolAttributes(functionName).retArgTypes[i];
			if (i != 1) cout << ", ";
			cout << typeName(varType) << " ";		
		}
		cout << ");" << endl;
        return nullptr;
    }

	    any visitBlockstmt(BParser::BlockstmtContext *ctx) override {
	    	// Perform some actions when visiting a block statement
		scopeLevel++;
		string blockName;
		string parentScope = curFuncName;

		if(nestedBlockCount.find(curFuncName) == nestedBlockCount.end()) {
			nestedBlockCount[curFuncName] = 0;
		}
		else {
			nestedBlockCount[curFuncName]++;
		}

		if (scopeLevel == 1) blockName = curFuncName;
		else if (scopeLevel == 2) blockName = curFuncName + "_$" + to_string(nestedBlockCount[curFuncName]);
		else blockName = curFuncName + "_" + to_string(nestedBlockCount[curFuncName]+1);

		curFuncName = blockName;
		if(scopeLevel > 1) {
			scopeStack.push_back(blockName);
		}

		cout << "{" << endl;
	    	for (auto stmt : ctx->statement()) {
	      	    visit(stmt);
			curFuncName = blockName;
	    	}
		cout << "}" << endl;
		if(scopeLevel > 1) {
			scopeStack.pop_back();
		}
		scopeLevel--;
		curFuncName = parentScope;
	    	return nullptr;
	    }

    any visitIfstmt(BParser::IfstmtContext *ctx) override {
		cout << "if (";
		visit(ctx->expr());
		cout << ") " ;

		visit(ctx->statement(0));
		if (ctx->ELSE()) {
	   		cout << endl << "else ";
	   		visit(ctx->statement(1));
		}
        return nullptr;
    }

    any visitWhilestmt(BParser::WhilestmtContext *ctx) override {
        cout << "while (";
        visit(ctx->expr());
        cout << ") ";
        visit(ctx->statement());
        return nullptr;
    }

    any visitExpressionstmt(BParser::ExpressionstmtContext *ctx) override {
		visit(ctx->expression());
		cout << ";" << endl;
        return nullptr;
    }

    any visitReturnstmt(BParser::ReturnstmtContext *ctx) override {
		cout << "return";
		if (ctx->expression()) {
			cout << " (";
			visit(ctx->expression());
			cout << ")";
		}
		cout << ";" << endl;
        return nullptr;
    }

    any visitNullstmt(BParser::NullstmtContext *ctx) override {
		cout << ";" << endl;
        return nullptr;
    }

    any visitExpr(BParser::ExprContext *ctx) override {
		// unary operator
        if(ctx->atom()) {
            if (ctx->PLUS()) cout << "+";
            else if (ctx->MINUS()) cout << "-";
	    	else if (ctx->NOT()) cout << "!";
	    	visit(ctx->atom()); 
        }
		// binary operator
		else if (ctx->MUL() || ctx->DIV() || ctx->PLUS() || ctx->MINUS() || 
		 		ctx->GT() || ctx->GTE() || ctx->LT() || ctx->LTE() || ctx->EQ() || ctx->NEQ() ||
		 		ctx->AND() || ctx->OR() ) {
	    	visit(ctx->expr(0));
	    	cout << " " << ctx->children[1]->getText() << " "; // print binary operator
	    	visit(ctx->expr(1));
		}
		// ternary operator
		else if (ctx->QUEST()) {
			visit(ctx->expr(0));
			cout << " ? ";
			visit(ctx->expr(1));
			cout << " : ";
			visit(ctx->expr(2));
		}
		else {
			int lineNum = ctx->getStart()->getLine();
			cout << "[ERROR] unrecognized expression operator " << ctx->children[1]->getText() << " in Line " << lineNum << endl;
			exit(-1); // error
        }	
        return nullptr;
    }
   
    any visitAtom(BParser::AtomContext *ctx) override {
		if (ctx->expression()) { // ( expression )
			cout << "(";
			visit(ctx->expression());
			cout << ")";
		}
		else	// name | constant | funcinvocation
			visit(ctx->children[0]);
        return nullptr;
    }
    
    any visitExpression(BParser::ExpressionContext *ctx) override {
        if (ctx->ASSN()) { // assignment
	   		visit(ctx->name());
	  		 cout << " = ";
		}
		visit(ctx->expr());
        return nullptr;
    }

    any visitFuncinvocation(BParser::FuncinvocationContext *ctx) override {
		cout << ctx->name()->getText() << "(";
		for (int i=0; i < ctx->expr().size(); i++) {
			if (i != 0) cout << ", ";
			visit(ctx->expr(i));
		}
		cout << ")";
        return nullptr;
    }
    
    any visitConstant(BParser::ConstantContext *ctx) override {
        cout << ctx->children[0]->getText();
        return nullptr;
    }
    
    any visitName(BParser::NameContext *ctx) override {
		cout << ctx->NAME()->getText();
        return nullptr;
    }
};




int main(int argc, const char* argv[]) {
    if (argc < 2) {
        cerr << "[Usage] " << argv[0] << "  <input-file>\n";
        exit(0);
    }
    std::ifstream stream;
    stream.open(argv[1]);
    if (stream.fail()) {
        cerr << argv[1] << " : file open fail\n";
        exit(0);
    }

	//cout << "/*-- B2C ANTLR visitor --*/\n";

	ANTLRInputStream inputStream(stream);
	BLexer lexer(&inputStream);
	CommonTokenStream tokenStream(&lexer);
	BParser parser(&tokenStream);
	ParseTree* tree = parser.program();

	// STEP 1. visit parse tree and build symbol tables for functions (PA#1)
	cout << endl << "/*** STEP 1. BUILD SYM_TABS *************" << endl;
	SymbolTableVisitor SymtabTree;
	SymtabTree.visit(tree);
	cout <<         " ***    end of step 1       *************/" << endl;

	// STEP 2. visit parse tree and perform type inference for 'auto' typed variables and functions (PA#2)
	cout << endl << "/*** STEP 2. ANALYZE TYPES  *************" << endl;
	
	while(true) {
		TypeAnalysisVisitor AnalyzeTree;
		AnalyzeTree.visit(tree);
		if (!AnalyzeTree.ischanged) break;
		AnalyzeTree.ischanged = false;
	}
	TypeAnalysisVisitor FinalAnalyzeTree;
	FinalAnalyzeTree.isfinal= true;
	FinalAnalyzeTree.visit(tree);
	cout <<         " ***    end of step 2       *************/" << endl;

	// STEP 3. visit parse tree and print out C code with correct types
	cout << endl << "/*** STEP 3. TRANSFORM to C *************/" << endl;
	PrintTreeVisitor PrintTree;
	PrintTree.visit(tree);

	return 0;
}
