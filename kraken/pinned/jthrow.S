
/w/target/pin/liblean_s3.so:     file format elf64-x86-64


Disassembly of section .init:

Disassembly of section .plt:

Disassembly of section .text:

0000000000001efc <jthrow>:
    1efc:	55                   	push   %rbp
    1efd:	53                   	push   %rbx
    1efe:	48 83 ec 08          	sub    $0x8,%rsp
    1f02:	48 89 fb             	mov    %rdi,%rbx
    1f05:	48 89 f5             	mov    %rsi,%rbp
    1f08:	48 8b 07             	mov    (%rdi),%rax
    1f0b:	48 8d 35 ee 50 00 00 	lea    0x50ee(%rip),%rsi        # 7000 <_fini+0xf74>
    1f12:	ff 50 30             	call   *0x30(%rax)
    1f15:	48 85 c0             	test   %rax,%rax
    1f18:	74 0f                	je     1f29 <jthrow+0x2d>
    1f1a:	48 89 c6             	mov    %rax,%rsi
    1f1d:	48 8b 03             	mov    (%rbx),%rax
    1f20:	48 89 ea             	mov    %rbp,%rdx
    1f23:	48 89 df             	mov    %rbx,%rdi
    1f26:	ff 50 70             	call   *0x70(%rax)
    1f29:	48 83 c4 08          	add    $0x8,%rsp
    1f2d:	5b                   	pop    %rbx
    1f2e:	5d                   	pop    %rbp
    1f2f:	c3                   	ret

Disassembly of section .fini:
