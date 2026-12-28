
/w/target/pin/liblean_s3.so:     file format elf64-x86-64


Disassembly of section .init:

Disassembly of section .plt:

Disassembly of section .text:

0000000000001c04 <sign_and_apply_headers>:
    1c04:	41 57                	push   %r15
    1c06:	41 56                	push   %r14
    1c08:	41 55                	push   %r13
    1c0a:	41 54                	push   %r12
    1c0c:	55                   	push   %rbp
    1c0d:	53                   	push   %rbx
    1c0e:	48 81 ec 18 37 00 00 	sub    $0x3718,%rsp
    1c15:	49 89 fc             	mov    %rdi,%r12
    1c18:	48 89 f7             	mov    %rsi,%rdi
    1c1b:	49 89 d5             	mov    %rdx,%r13
    1c1e:	49 89 ce             	mov    %rcx,%r14
    1c21:	4c 89 44 24 08       	mov    %r8,0x8(%rsp)
    1c26:	4c 89 cd             	mov    %r9,%rbp
    1c29:	ba 01 00 00 00       	mov    $0x1,%edx
    1c2e:	be ea 00 00 00       	mov    $0xea,%esi
    1c33:	b8 00 00 00 00       	mov    $0x0,%eax
    1c38:	e8 93 f5 ff ff       	call   11d0 <curl_easy_setopt@plt>
    1c3d:	48 8d bc 24 00 22 00 	lea    0x2200(%rsp),%rdi
    1c44:	00 
    1c45:	e8 b3 0a 00 00       	call   26fd <load_creds>
    1c4a:	48 89 c3             	mov    %rax,%rbx
    1c4d:	48 85 c0             	test   %rax,%rax
    1c50:	0f 85 e4 01 00 00    	jne    1e3a <sign_and_apply_headers+0x236>
    1c56:	bf 00 00 00 00       	mov    $0x0,%edi
    1c5b:	e8 e0 f4 ff ff       	call   1140 <time@plt>
    1c60:	48 89 44 24 18       	mov    %rax,0x18(%rsp)
    1c65:	4c 8d 7c 24 20       	lea    0x20(%rsp),%r15
    1c6a:	48 8d 7c 24 18       	lea    0x18(%rsp),%rdi
    1c6f:	4c 89 fe             	mov    %r15,%rsi
    1c72:	e8 49 f4 ff ff       	call   10c0 <gmtime_r@plt>
    1c77:	48 8d bc 24 e0 21 00 	lea    0x21e0(%rsp),%rdi
    1c7e:	00 
    1c7f:	4c 89 f9             	mov    %r15,%rcx
    1c82:	48 8d 15 44 54 00 00 	lea    0x5444(%rip),%rdx        # 70cd <_fini+0x1041>
    1c89:	be 20 00 00 00       	mov    $0x20,%esi
    1c8e:	e8 0d f5 ff ff       	call   11a0 <strftime@plt>
    1c93:	48 8d bc 24 d0 21 00 	lea    0x21d0(%rsp),%rdi
    1c9a:	00 
    1c9b:	4c 89 f9             	mov    %r15,%rcx
    1c9e:	48 8d 15 37 54 00 00 	lea    0x5437(%rip),%rdx        # 70dc <_fini+0x1050>
    1ca5:	be 10 00 00 00       	mov    $0x10,%esi
    1caa:	e8 f1 f4 ff ff       	call   11a0 <strftime@plt>
    1caf:	48 c7 84 24 c8 01 00 	movq   $0x0,0x1c8(%rsp)
    1cb6:	00 00 00 00 00 
    1cbb:	c6 84 24 d0 01 00 00 	movb   $0x2f,0x1d0(%rsp)
    1cc2:	2f 
    1cc3:	48 89 ef             	mov    %rbp,%rdi
    1cc6:	e8 d5 f3 ff ff       	call   10a0 <strlen@plt>
    1ccb:	48 89 c6             	mov    %rax,%rsi
    1cce:	48 8d 94 24 d1 01 00 	lea    0x1d1(%rsp),%rdx
    1cd5:	00 
    1cd6:	4c 8d 84 24 c8 01 00 	lea    0x1c8(%rsp),%r8
    1cdd:	00 
    1cde:	b9 ff 1f 00 00       	mov    $0x1fff,%ecx
    1ce3:	48 89 ef             	mov    %rbp,%rdi
    1ce6:	e8 50 f9 ff ff       	call   163b <pure_uri_encode_path>
    1ceb:	85 c0                	test   %eax,%eax
    1ced:	0f 85 59 01 00 00    	jne    1e4c <sign_and_apply_headers+0x248>
    1cf3:	48 8d bc 24 c0 00 00 	lea    0xc0(%rsp),%rdi
    1cfa:	00 
    1cfb:	4c 8b 84 24 50 37 00 	mov    0x3750(%rsp),%r8
    1d02:	00 
    1d03:	48 8b 4c 24 08       	mov    0x8(%rsp),%rcx
    1d08:	48 8d 15 4d 53 00 00 	lea    0x534d(%rip),%rdx        # 705c <_fini+0xfd0>
    1d0f:	be 00 01 00 00       	mov    $0x100,%esi
    1d14:	b8 00 00 00 00       	mov    $0x0,%eax
    1d19:	e8 92 f3 ff ff       	call   10b0 <snprintf@plt>
    1d1e:	3d ff 00 00 00       	cmp    $0xff,%eax
    1d23:	0f 87 39 01 00 00    	ja     1e62 <sign_and_apply_headers+0x25e>
    1d29:	4c 89 74 24 60       	mov    %r14,0x60(%rsp)
    1d2e:	48 8d 84 24 c0 00 00 	lea    0xc0(%rsp),%rax
    1d35:	00 
    1d36:	48 89 44 24 68       	mov    %rax,0x68(%rsp)
    1d3b:	48 8d 84 24 d0 01 00 	lea    0x1d0(%rsp),%rax
    1d42:	00 
    1d43:	48 89 44 24 70       	mov    %rax,0x70(%rsp)
    1d48:	48 8d 05 49 54 00 00 	lea    0x5449(%rip),%rax        # 7198 <_fini+0x110c>
    1d4f:	48 89 44 24 78       	mov    %rax,0x78(%rsp)
    1d54:	48 8d 84 24 e0 21 00 	lea    0x21e0(%rsp),%rax
    1d5b:	00 
    1d5c:	48 89 84 24 80 00 00 	mov    %rax,0x80(%rsp)
    1d63:	00 
    1d64:	48 8d 84 24 d0 21 00 	lea    0x21d0(%rsp),%rax
    1d6b:	00 
    1d6c:	48 89 84 24 88 00 00 	mov    %rax,0x88(%rsp)
    1d73:	00 
    1d74:	48 8b 84 24 50 37 00 	mov    0x3750(%rsp),%rax
    1d7b:	00 
    1d7c:	48 89 84 24 90 00 00 	mov    %rax,0x90(%rsp)
    1d83:	00 
    1d84:	48 8d 05 88 53 00 00 	lea    0x5388(%rip),%rax        # 7113 <_fini+0x1087>
    1d8b:	48 89 84 24 98 00 00 	mov    %rax,0x98(%rsp)
    1d92:	00 
    1d93:	48 8d 84 24 00 22 00 	lea    0x2200(%rsp),%rax
    1d9a:	00 
    1d9b:	48 89 84 24 a0 00 00 	mov    %rax,0xa0(%rsp)
    1da2:	00 
    1da3:	48 8d 84 24 80 22 00 	lea    0x2280(%rsp),%rax
    1daa:	00 
    1dab:	48 89 84 24 a8 00 00 	mov    %rax,0xa8(%rsp)
    1db2:	00 
    1db3:	83 bc 24 00 37 00 00 	cmpl   $0x0,0x3700(%rsp)
    1dba:	00 
    1dbb:	74 08                	je     1dc5 <sign_and_apply_headers+0x1c1>
    1dbd:	48 8d 9c 24 00 23 00 	lea    0x2300(%rsp),%rbx
    1dc4:	00 
    1dc5:	48 89 9c 24 b0 00 00 	mov    %rbx,0xb0(%rsp)
    1dcc:	00 
    1dcd:	48 8b 84 24 58 37 00 	mov    0x3758(%rsp),%rax
    1dd4:	00 
    1dd5:	48 89 84 24 b8 00 00 	mov    %rax,0xb8(%rsp)
    1ddc:	00 
    1ddd:	48 c7 44 24 58 00 00 	movq   $0x0,0x58(%rsp)
    1de4:	00 00 
    1de6:	48 8d 74 24 58       	lea    0x58(%rsp),%rsi
    1deb:	48 8d 7c 24 60       	lea    0x60(%rsp),%rdi
    1df0:	e8 77 f9 ff ff       	call   176c <pure_sign_request>
    1df5:	85 c0                	test   %eax,%eax
    1df7:	75 7f                	jne    1e78 <sign_and_apply_headers+0x274>
    1df9:	48 8d 8c 24 e0 21 00 	lea    0x21e0(%rsp),%rcx
    1e00:	00 
    1e01:	48 8d 15 27 53 00 00 	lea    0x5327(%rip),%rdx        # 712f <_fini+0x10a3>
    1e08:	4c 89 ee             	mov    %r13,%rsi
    1e0b:	4c 89 e7             	mov    %r12,%rdi
    1e0e:	e8 53 fd ff ff       	call   1b66 <add_field>
    1e13:	bb ff ff ff ff       	mov    $0xffffffff,%ebx
    1e18:	85 c0                	test   %eax,%eax
    1e1a:	74 72                	je     1e8e <sign_and_apply_headers+0x28a>
    1e1c:	48 8d 7c 24 58       	lea    0x58(%rsp),%rdi
    1e21:	e8 c3 fd ff ff       	call   1be9 <pure_sign_result_free>
    1e26:	89 d8                	mov    %ebx,%eax
    1e28:	48 81 c4 18 37 00 00 	add    $0x3718,%rsp
    1e2f:	5b                   	pop    %rbx
    1e30:	5d                   	pop    %rbp
    1e31:	41 5c                	pop    %r12
    1e33:	41 5d                	pop    %r13
    1e35:	41 5e                	pop    %r14
    1e37:	41 5f                	pop    %r15
    1e39:	c3                   	ret
    1e3a:	48 89 c6             	mov    %rax,%rsi
    1e3d:	4c 89 e7             	mov    %r12,%rdi
    1e40:	e8 b7 00 00 00       	call   1efc <jthrow>
    1e45:	bb ff ff ff ff       	mov    $0xffffffff,%ebx
    1e4a:	eb da                	jmp    1e26 <sign_and_apply_headers+0x222>
    1e4c:	48 8d 35 90 52 00 00 	lea    0x5290(%rip),%rsi        # 70e3 <_fini+0x1057>
    1e53:	4c 89 e7             	mov    %r12,%rdi
    1e56:	e8 a1 00 00 00       	call   1efc <jthrow>
    1e5b:	bb ff ff ff ff       	mov    $0xffffffff,%ebx
    1e60:	eb c4                	jmp    1e26 <sign_and_apply_headers+0x222>
    1e62:	48 8d 35 8e 52 00 00 	lea    0x528e(%rip),%rsi        # 70f7 <_fini+0x106b>
    1e69:	4c 89 e7             	mov    %r12,%rdi
    1e6c:	e8 8b 00 00 00       	call   1efc <jthrow>
    1e71:	bb ff ff ff ff       	mov    $0xffffffff,%ebx
    1e76:	eb ae                	jmp    1e26 <sign_and_apply_headers+0x222>
    1e78:	48 8d 35 97 52 00 00 	lea    0x5297(%rip),%rsi        # 7116 <_fini+0x108a>
    1e7f:	4c 89 e7             	mov    %r12,%rdi
    1e82:	e8 75 00 00 00       	call   1efc <jthrow>
    1e87:	bb ff ff ff ff       	mov    $0xffffffff,%ebx
    1e8c:	eb 98                	jmp    1e26 <sign_and_apply_headers+0x222>
    1e8e:	48 8b 8c 24 58 37 00 	mov    0x3758(%rsp),%rcx
    1e95:	00 
    1e96:	48 8d 15 9d 52 00 00 	lea    0x529d(%rip),%rdx        # 713a <_fini+0x10ae>
    1e9d:	4c 89 ee             	mov    %r13,%rsi
    1ea0:	4c 89 e7             	mov    %r12,%rdi
    1ea3:	e8 be fc ff ff       	call   1b66 <add_field>
    1ea8:	85 c0                	test   %eax,%eax
    1eaa:	0f 85 6c ff ff ff    	jne    1e1c <sign_and_apply_headers+0x218>
    1eb0:	83 bc 24 00 37 00 00 	cmpl   $0x0,0x3700(%rsp)
    1eb7:	00 
    1eb8:	74 22                	je     1edc <sign_and_apply_headers+0x2d8>
    1eba:	48 8d 8c 24 00 23 00 	lea    0x2300(%rsp),%rcx
    1ec1:	00 
    1ec2:	48 8d 15 86 52 00 00 	lea    0x5286(%rip),%rdx        # 714f <_fini+0x10c3>
    1ec9:	4c 89 ee             	mov    %r13,%rsi
    1ecc:	4c 89 e7             	mov    %r12,%rdi
    1ecf:	e8 92 fc ff ff       	call   1b66 <add_field>
    1ed4:	85 c0                	test   %eax,%eax
    1ed6:	0f 85 40 ff ff ff    	jne    1e1c <sign_and_apply_headers+0x218>
    1edc:	48 8b 4c 24 58       	mov    0x58(%rsp),%rcx
    1ee1:	48 8d 15 7c 52 00 00 	lea    0x527c(%rip),%rdx        # 7164 <_fini+0x10d8>
    1ee8:	4c 89 ee             	mov    %r13,%rsi
    1eeb:	4c 89 e7             	mov    %r12,%rdi
    1eee:	e8 73 fc ff ff       	call   1b66 <add_field>
    1ef3:	f7 d8                	neg    %eax
    1ef5:	19 db                	sbb    %ebx,%ebx
    1ef7:	e9 20 ff ff ff       	jmp    1e1c <sign_and_apply_headers+0x218>

Disassembly of section .fini:
