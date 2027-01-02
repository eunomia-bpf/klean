CXX := clang++-19
LLVM_CONFIG := llvm-config-19
LLVM_FLAGS := $(patsubst -I%,-isystem %,$(shell $(LLVM_CONFIG) --cxxflags))

klean_ir_dump: klean_ir_dump.cpp Makefile
	$(CXX) $(LLVM_FLAGS) -std=c++17 -O2 -Wall -Wextra -Werror $< -o $@ $(shell $(LLVM_CONFIG) --ldflags) -lLLVM-19

.PHONY: clean
clean:
	$(RM) klean_ir_dump
