
/w/target/pin/liblean_s3.so:     file format elf64-x86-64


Disassembly of section .init:

Disassembly of section .plt:

Disassembly of section .text:

0000000000002a65 <sink_write>:
    2a65:	41 54                	push   %r12
    2a67:	55                   	push   %rbp
    2a68:	53                   	push   %rbx
    2a69:	48 89 f8             	mov    %rdi,%rax
    2a6c:	48 89 cb             	mov    %rcx,%rbx
    2a6f:	48 0f af f2          	imul   %rdx,%rsi
    2a73:	49 89 f4             	mov    %rsi,%r12
    2a76:	48 8b 51 08          	mov    0x8(%rcx),%rdx
    2a7a:	48 8b 79 10          	mov    0x10(%rcx),%rdi
    2a7e:	48 89 d5             	mov    %rdx,%rbp
    2a81:	48 29 fd             	sub    %rdi,%rbp
    2a84:	48 39 fa             	cmp    %rdi,%rdx
    2a87:	ba 00 00 00 00       	mov    $0x0,%edx
    2a8c:	48 0f 46 ea          	cmovbe %rdx,%rbp
    2a90:	48 39 f5             	cmp    %rsi,%rbp
    2a93:	48 0f 47 ee          	cmova  %rsi,%rbp
    2a97:	48 03 39             	add    (%rcx),%rdi
    2a9a:	48 89 ea             	mov    %rbp,%rdx
    2a9d:	48 89 c6             	mov    %rax,%rsi
    2aa0:	e8 8b e6 ff ff       	call   1130 <memcpy@plt>
    2aa5:	48 01 6b 10          	add    %rbp,0x10(%rbx)
    2aa9:	4c 89 e0             	mov    %r12,%rax
    2aac:	5b                   	pop    %rbx
    2aad:	5d                   	pop    %rbp
    2aae:	41 5c                	pop    %r12
    2ab0:	c3                   	ret

Disassembly of section .fini:
