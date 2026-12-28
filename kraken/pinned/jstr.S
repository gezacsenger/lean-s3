
/w/target/pin/liblean_s3.so:     file format elf64-x86-64


Disassembly of section .init:

Disassembly of section .plt:

Disassembly of section .text:

0000000000001f30 <jstr>:
    1f30:	41 55                	push   %r13
    1f32:	41 54                	push   %r12
    1f34:	55                   	push   %rbp
    1f35:	53                   	push   %rbx
    1f36:	48 83 ec 08          	sub    $0x8,%rsp
    1f3a:	48 89 f5             	mov    %rsi,%rbp
    1f3d:	48 85 f6             	test   %rsi,%rsi
    1f40:	0f 84 95 00 00 00    	je     1fdb <jstr+0xab>
    1f46:	48 89 fb             	mov    %rdi,%rbx
    1f49:	48 8b 07             	mov    (%rdi),%rax
    1f4c:	ff 90 20 07 00 00    	call   *0x720(%rax)
    1f52:	84 c0                	test   %al,%al
    1f54:	0f 85 86 00 00 00    	jne    1fe0 <jstr+0xb0>
    1f5a:	48 8b 03             	mov    (%rbx),%rax
    1f5d:	ba 00 00 00 00       	mov    $0x0,%edx
    1f62:	48 89 ee             	mov    %rbp,%rsi
    1f65:	48 89 df             	mov    %rbx,%rdi
    1f68:	ff 90 48 05 00 00    	call   *0x548(%rax)
    1f6e:	49 89 c4             	mov    %rax,%r12
    1f71:	48 85 c0             	test   %rax,%rax
    1f74:	74 30                	je     1fa6 <jstr+0x76>
    1f76:	48 89 c7             	mov    %rax,%rdi
    1f79:	e8 72 f2 ff ff       	call   11f0 <strdup@plt>
    1f7e:	49 89 c5             	mov    %rax,%r13
    1f81:	48 8b 03             	mov    (%rbx),%rax
    1f84:	4c 89 e2             	mov    %r12,%rdx
    1f87:	48 89 ee             	mov    %rbp,%rsi
    1f8a:	48 89 df             	mov    %rbx,%rdi
    1f8d:	ff 90 50 05 00 00    	call   *0x550(%rax)
    1f93:	4d 85 ed             	test   %r13,%r13
    1f96:	74 32                	je     1fca <jstr+0x9a>
    1f98:	4c 89 e8             	mov    %r13,%rax
    1f9b:	48 83 c4 08          	add    $0x8,%rsp
    1f9f:	5b                   	pop    %rbx
    1fa0:	5d                   	pop    %rbp
    1fa1:	41 5c                	pop    %r12
    1fa3:	41 5d                	pop    %r13
    1fa5:	c3                   	ret
    1fa6:	48 8b 03             	mov    (%rbx),%rax
    1fa9:	48 89 df             	mov    %rbx,%rdi
    1fac:	ff 90 20 07 00 00    	call   *0x720(%rax)
    1fb2:	4d 89 e5             	mov    %r12,%r13
    1fb5:	84 c0                	test   %al,%al
    1fb7:	75 df                	jne    1f98 <jstr+0x68>
    1fb9:	48 8d 35 54 50 00 00 	lea    0x5054(%rip),%rsi        # 7014 <_fini+0xf88>
    1fc0:	48 89 df             	mov    %rbx,%rdi
    1fc3:	e8 34 ff ff ff       	call   1efc <jthrow>
    1fc8:	eb ce                	jmp    1f98 <jstr+0x68>
    1fca:	48 8d 35 43 50 00 00 	lea    0x5043(%rip),%rsi        # 7014 <_fini+0xf88>
    1fd1:	48 89 df             	mov    %rbx,%rdi
    1fd4:	e8 23 ff ff ff       	call   1efc <jthrow>
    1fd9:	eb bd                	jmp    1f98 <jstr+0x68>
    1fdb:	49 89 f5             	mov    %rsi,%r13
    1fde:	eb b8                	jmp    1f98 <jstr+0x68>
    1fe0:	41 bd 00 00 00 00    	mov    $0x0,%r13d
    1fe6:	eb b0                	jmp    1f98 <jstr+0x68>

Disassembly of section .fini:
