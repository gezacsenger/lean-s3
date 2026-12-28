
/w/target/pin/liblean_s3.so:     file format elf64-x86-64


Disassembly of section .init:

Disassembly of section .plt:

Disassembly of section .text:

0000000000001be9 <pure_sign_result_free>:
    1be9:	48 85 ff             	test   %rdi,%rdi
    1bec:	74 15                	je     1c03 <pure_sign_result_free+0x1a>
    1bee:	53                   	push   %rbx
    1bef:	48 89 fb             	mov    %rdi,%rbx
    1bf2:	48 8b 3f             	mov    (%rdi),%rdi
    1bf5:	e8 46 f4 ff ff       	call   1040 <free@plt>
    1bfa:	48 c7 03 00 00 00 00 	movq   $0x0,(%rbx)
    1c01:	5b                   	pop    %rbx
    1c02:	c3                   	ret
    1c03:	c3                   	ret

Disassembly of section .fini:
