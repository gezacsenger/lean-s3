
/w/target/pin/liblean_s3.so:     file format elf64-x86-64


Disassembly of section .init:

Disassembly of section .plt:

Disassembly of section .text:

0000000000002029 <build_host>:
    2029:	41 54                	push   %r12
    202b:	55                   	push   %rbp
    202c:	53                   	push   %rbx
    202d:	49 89 fc             	mov    %rdi,%r12
    2030:	48 89 f5             	mov    %rsi,%rbp
    2033:	4d 85 c0             	test   %r8,%r8
    2036:	74 3f                	je     2077 <build_host+0x4e>
    2038:	4c 89 c3             	mov    %r8,%rbx
    203b:	41 80 38 00          	cmpb   $0x0,(%r8)
    203f:	74 36                	je     2077 <build_host+0x4e>
    2041:	48 8d 35 10 50 00 00 	lea    0x5010(%rip),%rsi        # 7058 <_fini+0xfcc>
    2048:	4c 89 c7             	mov    %r8,%rdi
    204b:	e8 d0 f1 ff ff       	call   1220 <strstr@plt>
    2050:	48 8d 50 03          	lea    0x3(%rax),%rdx
    2054:	48 85 c0             	test   %rax,%rax
    2057:	48 0f 45 da          	cmovne %rdx,%rbx
    205b:	48 89 d9             	mov    %rbx,%rcx
    205e:	48 8d 15 b9 51 00 00 	lea    0x51b9(%rip),%rdx        # 721e <_fini+0x1192>
    2065:	48 89 ee             	mov    %rbp,%rsi
    2068:	4c 89 e7             	mov    %r12,%rdi
    206b:	b8 00 00 00 00       	mov    $0x0,%eax
    2070:	e8 3b f0 ff ff       	call   10b0 <snprintf@plt>
    2075:	eb 28                	jmp    209f <build_host+0x76>
    2077:	48 85 c9             	test   %rcx,%rcx
    207a:	4c 8d 05 c4 4f 00 00 	lea    0x4fc4(%rip),%r8        # 7045 <_fini+0xfb9>
    2081:	4c 0f 45 c1          	cmovne %rcx,%r8
    2085:	48 89 d1             	mov    %rdx,%rcx
    2088:	48 8d 15 cd 4f 00 00 	lea    0x4fcd(%rip),%rdx        # 705c <_fini+0xfd0>
    208f:	48 89 ee             	mov    %rbp,%rsi
    2092:	4c 89 e7             	mov    %r12,%rdi
    2095:	b8 00 00 00 00       	mov    $0x0,%eax
    209a:	e8 11 f0 ff ff       	call   10b0 <snprintf@plt>
    209f:	41 c6 44 2c ff 00    	movb   $0x0,-0x1(%r12,%rbp,1)
    20a5:	5b                   	pop    %rbx
    20a6:	5d                   	pop    %rbp
    20a7:	41 5c                	pop    %r12
    20a9:	c3                   	ret

Disassembly of section .fini:
