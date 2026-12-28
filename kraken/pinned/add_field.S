
/w/target/pin/liblean_s3.so:     file format elf64-x86-64


Disassembly of section .init:

Disassembly of section .plt:

Disassembly of section .text:

0000000000001b66 <add_field>:
    1b66:	55                   	push   %rbp
    1b67:	53                   	push   %rbx
    1b68:	48 81 ec 08 18 00 00 	sub    $0x1808,%rsp
    1b6f:	48 89 fd             	mov    %rdi,%rbp
    1b72:	48 89 f3             	mov    %rsi,%rbx
    1b75:	49 89 c8             	mov    %rcx,%r8
    1b78:	48 89 e7             	mov    %rsp,%rdi
    1b7b:	48 89 d1             	mov    %rdx,%rcx
    1b7e:	48 8d 15 28 55 00 00 	lea    0x5528(%rip),%rdx        # 70ad <_fini+0x1021>
    1b85:	be 00 18 00 00       	mov    $0x1800,%esi
    1b8a:	b8 00 00 00 00       	mov    $0x0,%eax
    1b8f:	e8 1c f5 ff ff       	call   10b0 <snprintf@plt>
    1b94:	3d ff 17 00 00       	cmp    $0x17ff,%eax
    1b99:	77 22                	ja     1bbd <add_field+0x57>
    1b9b:	48 89 e6             	mov    %rsp,%rsi
    1b9e:	48 8b 3b             	mov    (%rbx),%rdi
    1ba1:	e8 ea f4 ff ff       	call   1090 <curl_slist_append@plt>
    1ba6:	48 85 c0             	test   %rax,%rax
    1ba9:	74 28                	je     1bd3 <add_field+0x6d>
    1bab:	48 89 03             	mov    %rax,(%rbx)
    1bae:	b8 00 00 00 00       	mov    $0x0,%eax
    1bb3:	48 81 c4 08 18 00 00 	add    $0x1808,%rsp
    1bba:	5b                   	pop    %rbx
    1bbb:	5d                   	pop    %rbp
    1bbc:	c3                   	ret
    1bbd:	48 8d 35 f0 54 00 00 	lea    0x54f0(%rip),%rsi        # 70b4 <_fini+0x1028>
    1bc4:	48 89 ef             	mov    %rbp,%rdi
    1bc7:	e8 30 03 00 00       	call   1efc <jthrow>
    1bcc:	b8 ff ff ff ff       	mov    $0xffffffff,%eax
    1bd1:	eb e0                	jmp    1bb3 <add_field+0x4d>
    1bd3:	48 8d 35 3a 54 00 00 	lea    0x543a(%rip),%rsi        # 7014 <_fini+0xf88>
    1bda:	48 89 ef             	mov    %rbp,%rdi
    1bdd:	e8 1a 03 00 00       	call   1efc <jthrow>
    1be2:	b8 ff ff ff ff       	mov    $0xffffffff,%eax
    1be7:	eb ca                	jmp    1bb3 <add_field+0x4d>

Disassembly of section .fini:
