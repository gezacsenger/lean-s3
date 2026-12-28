
/w/target/pin/liblean_s3.so:     file format elf64-x86-64


Disassembly of section .init:

Disassembly of section .plt:

Disassembly of section .text:

000000000000176c <pure_sign_request>:
    176c:	41 57                	push   %r15
    176e:	41 56                	push   %r14
    1770:	41 55                	push   %r13
    1772:	41 54                	push   %r12
    1774:	55                   	push   %rbp
    1775:	53                   	push   %rbx
    1776:	48 81 ec 28 a5 00 00 	sub    $0xa528,%rsp
    177d:	48 89 fb             	mov    %rdi,%rbx
    1780:	49 89 f5             	mov    %rsi,%r13
    1783:	48 8b 47 50          	mov    0x50(%rdi),%rax
    1787:	48 85 c0             	test   %rax,%rax
    178a:	74 09                	je     1795 <pure_sign_request+0x29>
    178c:	80 38 00             	cmpb   $0x0,(%rax)
    178f:	0f 85 cd 02 00 00    	jne    1a62 <pure_sign_request+0x2f6>
    1795:	48 8b 4b 08          	mov    0x8(%rbx),%rcx
    1799:	48 8d bc 24 20 85 00 	lea    0x8520(%rsp),%rdi
    17a0:	00 
    17a1:	4c 8b 4b 20          	mov    0x20(%rbx),%r9
    17a5:	4c 8b 43 58          	mov    0x58(%rbx),%r8
    17a9:	48 8d 15 80 5b 00 00 	lea    0x5b80(%rip),%rdx        # 7330 <_fini+0x12a4>
    17b0:	be 00 20 00 00       	mov    $0x2000,%esi
    17b5:	b8 00 00 00 00       	mov    $0x0,%eax
    17ba:	e8 f1 f8 ff ff       	call   10b0 <snprintf@plt>
    17bf:	48 be 68 6f 73 74 3b 	movabs $0x612d783b74736f68,%rsi
    17c6:	78 2d 61 
    17c9:	48 bf 6d 7a 2d 63 6f 	movabs $0x65746e6f632d7a6d,%rdi
    17d0:	6e 74 65 
    17d3:	48 89 b4 24 20 84 00 	mov    %rsi,0x8420(%rsp)
    17da:	00 
    17db:	48 89 bc 24 28 84 00 	mov    %rdi,0x8428(%rsp)
    17e2:	00 
    17e3:	48 be 6e 74 2d 73 68 	movabs $0x35326168732d746e,%rsi
    17ea:	61 32 35 
    17ed:	48 bf 36 3b 78 2d 61 	movabs $0x2d7a6d612d783b36,%rdi
    17f4:	6d 7a 2d 
    17f7:	48 89 b4 24 30 84 00 	mov    %rsi,0x8430(%rsp)
    17fe:	00 
    17ff:	48 89 bc 24 38 84 00 	mov    %rdi,0x8438(%rsp)
    1806:	00 
    1807:	c7 84 24 40 84 00 00 	movl   $0x65746164,0x8440(%rsp)
    180e:	64 61 74 65 
    1812:	c6 84 24 44 84 00 00 	movb   $0x0,0x8444(%rsp)
    1819:	00 
    181a:	3d ff 1f 00 00       	cmp    $0x1fff,%eax
    181f:	0f 87 0f 03 00 00    	ja     1b34 <pure_sign_request+0x3c8>
    1825:	48 8d bc 24 20 04 00 	lea    0x420(%rsp),%rdi
    182c:	00 
    182d:	48 83 ec 08          	sub    $0x8,%rsp
    1831:	ff 73 58             	push   0x58(%rbx)
    1834:	48 8d 84 24 30 84 00 	lea    0x8430(%rsp),%rax
    183b:	00 
    183c:	50                   	push   %rax
    183d:	48 8d 84 24 38 85 00 	lea    0x8538(%rsp),%rax
    1844:	00 
    1845:	50                   	push   %rax
    1846:	4c 8b 4b 18          	mov    0x18(%rbx),%r9
    184a:	4c 8b 43 10          	mov    0x10(%rbx),%r8
    184e:	48 8b 0b             	mov    (%rbx),%rcx
    1851:	48 8d 15 b7 59 00 00 	lea    0x59b7(%rip),%rdx        # 720f <_fini+0x1183>
    1858:	be 00 80 00 00       	mov    $0x8000,%esi
    185d:	b8 00 00 00 00       	mov    $0x0,%eax
    1862:	e8 49 f8 ff ff       	call   10b0 <snprintf@plt>
    1867:	89 c2                	mov    %eax,%edx
    1869:	48 83 c4 20          	add    $0x20,%rsp
    186d:	3d ff 7f 00 00       	cmp    $0x7fff,%eax
    1872:	0f 87 c6 02 00 00    	ja     1b3e <pure_sign_request+0x3d2>
    1878:	48 8d b4 24 20 04 00 	lea    0x420(%rsp),%rsi
    187f:	00 
    1880:	49 89 e4             	mov    %rsp,%r12
    1883:	4c 89 e7             	mov    %r12,%rdi
    1886:	e8 73 44 00 00       	call   5cfe <Hacl_Hash_SHA2_hash_256>
    188b:	48 8d ac 24 d0 03 00 	lea    0x3d0(%rsp),%rbp
    1892:	00 
    1893:	48 89 ea             	mov    %rbp,%rdx
    1896:	be 20 00 00 00       	mov    $0x20,%esi
    189b:	4c 89 e7             	mov    %r12,%rdi
    189e:	e8 88 fe ff ff       	call   172b <hex_encode>
    18a3:	48 8b 4b 20          	mov    0x20(%rbx),%rcx
    18a7:	48 8d bc 24 d0 01 00 	lea    0x1d0(%rsp),%rdi
    18ae:	00 
    18af:	55                   	push   %rbp
    18b0:	ff 73 38             	push   0x38(%rbx)
    18b3:	4c 8b 4b 30          	mov    0x30(%rbx),%r9
    18b7:	4c 8b 43 28          	mov    0x28(%rbx),%r8
    18bb:	48 8d 15 9e 5a 00 00 	lea    0x5a9e(%rip),%rdx        # 7360 <_fini+0x12d4>
    18c2:	be 00 02 00 00       	mov    $0x200,%esi
    18c7:	b8 00 00 00 00       	mov    $0x0,%eax
    18cc:	e8 df f7 ff ff       	call   10b0 <snprintf@plt>
    18d1:	41 89 c4             	mov    %eax,%r12d
    18d4:	48 83 c4 10          	add    $0x10,%rsp
    18d8:	3d ff 01 00 00       	cmp    $0x1ff,%eax
    18dd:	0f 87 65 02 00 00    	ja     1b48 <pure_sign_request+0x3dc>
    18e3:	4c 8b 73 48          	mov    0x48(%rbx),%r14
    18e7:	4c 89 f7             	mov    %r14,%rdi
    18ea:	e8 b1 f7 ff ff       	call   10a0 <strlen@plt>
    18ef:	48 89 c5             	mov    %rax,%rbp
    18f2:	48 3d fc 00 00 00    	cmp    $0xfc,%rax
    18f8:	0f 87 54 02 00 00    	ja     1b52 <pure_sign_request+0x3e6>
    18fe:	4c 8d bc 24 d0 00 00 	lea    0xd0(%rsp),%r15
    1905:	00 
    1906:	c7 84 24 d0 00 00 00 	movl   $0x34535741,0xd0(%rsp)
    190d:	41 57 53 34 
    1911:	48 8d bc 24 d4 00 00 	lea    0xd4(%rsp),%rdi
    1918:	00 
    1919:	48 89 c2             	mov    %rax,%rdx
    191c:	4c 89 f6             	mov    %r14,%rsi
    191f:	e8 0c f8 ff ff       	call   1130 <memcpy@plt>
    1924:	4c 8b 73 28          	mov    0x28(%rbx),%r14
    1928:	4c 89 f7             	mov    %r14,%rdi
    192b:	e8 70 f7 ff ff       	call   10a0 <strlen@plt>
    1930:	8d 55 04             	lea    0x4(%rbp),%edx
    1933:	48 8d ac 24 b0 00 00 	lea    0xb0(%rsp),%rbp
    193a:	00 
    193b:	41 89 c0             	mov    %eax,%r8d
    193e:	4c 89 f1             	mov    %r14,%rcx
    1941:	4c 89 fe             	mov    %r15,%rsi
    1944:	48 89 ef             	mov    %rbp,%rdi
    1947:	e8 2e 44 00 00       	call   5d7a <Hacl_HMAC_compute_sha2_256>
    194c:	4c 8b 7b 30          	mov    0x30(%rbx),%r15
    1950:	4c 89 ff             	mov    %r15,%rdi
    1953:	e8 48 f7 ff ff       	call   10a0 <strlen@plt>
    1958:	4c 8d b4 24 90 00 00 	lea    0x90(%rsp),%r14
    195f:	00 
    1960:	41 89 c0             	mov    %eax,%r8d
    1963:	4c 89 f9             	mov    %r15,%rcx
    1966:	ba 20 00 00 00       	mov    $0x20,%edx
    196b:	48 89 ee             	mov    %rbp,%rsi
    196e:	4c 89 f7             	mov    %r14,%rdi
    1971:	e8 04 44 00 00       	call   5d7a <Hacl_HMAC_compute_sha2_256>
    1976:	4c 8b 7b 38          	mov    0x38(%rbx),%r15
    197a:	4c 89 ff             	mov    %r15,%rdi
    197d:	e8 1e f7 ff ff       	call   10a0 <strlen@plt>
    1982:	41 89 c0             	mov    %eax,%r8d
    1985:	4c 89 f9             	mov    %r15,%rcx
    1988:	ba 20 00 00 00       	mov    $0x20,%edx
    198d:	4c 89 f6             	mov    %r14,%rsi
    1990:	48 89 ef             	mov    %rbp,%rdi
    1993:	e8 e2 43 00 00       	call   5d7a <Hacl_HMAC_compute_sha2_256>
    1998:	41 b8 0c 00 00 00    	mov    $0xc,%r8d
    199e:	48 8d 0d 7c 58 00 00 	lea    0x587c(%rip),%rcx        # 7221 <_fini+0x1195>
    19a5:	ba 20 00 00 00       	mov    $0x20,%edx
    19aa:	48 89 ee             	mov    %rbp,%rsi
    19ad:	4c 89 f7             	mov    %r14,%rdi
    19b0:	e8 c5 43 00 00       	call   5d7a <Hacl_HMAC_compute_sha2_256>
    19b5:	48 8d 8c 24 d0 01 00 	lea    0x1d0(%rsp),%rcx
    19bc:	00 
    19bd:	48 8d 6c 24 70       	lea    0x70(%rsp),%rbp
    19c2:	45 89 e0             	mov    %r12d,%r8d
    19c5:	ba 20 00 00 00       	mov    $0x20,%edx
    19ca:	4c 89 f6             	mov    %r14,%rsi
    19cd:	48 89 ef             	mov    %rbp,%rdi
    19d0:	e8 a5 43 00 00       	call   5d7a <Hacl_HMAC_compute_sha2_256>
    19d5:	48 8d 54 24 20       	lea    0x20(%rsp),%rdx
    19da:	be 20 00 00 00       	mov    $0x20,%esi
    19df:	48 89 ef             	mov    %rbp,%rdi
    19e2:	e8 44 fd ff ff       	call   172b <hex_encode>
    19e7:	bf 00 04 00 00       	mov    $0x400,%edi
    19ec:	e8 5f f7 ff ff       	call   1150 <malloc@plt>
    19f1:	48 89 c5             	mov    %rax,%rbp
    19f4:	48 85 c0             	test   %rax,%rax
    19f7:	0f 84 5f 01 00 00    	je     1b5c <pure_sign_request+0x3f0>
    19fd:	48 8b 4b 40          	mov    0x40(%rbx),%rcx
    1a01:	48 83 ec 08          	sub    $0x8,%rsp
    1a05:	48 8d 44 24 28       	lea    0x28(%rsp),%rax
    1a0a:	50                   	push   %rax
    1a0b:	48 8d 84 24 30 84 00 	lea    0x8430(%rsp),%rax
    1a12:	00 
    1a13:	50                   	push   %rax
    1a14:	ff 73 38             	push   0x38(%rbx)
    1a17:	4c 8b 4b 30          	mov    0x30(%rbx),%r9
    1a1b:	4c 8b 43 28          	mov    0x28(%rbx),%r8
    1a1f:	48 8d 15 6a 59 00 00 	lea    0x596a(%rip),%rdx        # 7390 <_fini+0x1304>
    1a26:	be 00 04 00 00       	mov    $0x400,%esi
    1a2b:	48 89 ef             	mov    %rbp,%rdi
    1a2e:	b8 00 00 00 00       	mov    $0x0,%eax
    1a33:	e8 78 f6 ff ff       	call   10b0 <snprintf@plt>
    1a38:	48 83 c4 20          	add    $0x20,%rsp
    1a3c:	3d ff 03 00 00       	cmp    $0x3ff,%eax
    1a41:	0f 87 db 00 00 00    	ja     1b22 <pure_sign_request+0x3b6>
    1a47:	49 89 6d 00          	mov    %rbp,0x0(%r13)
    1a4b:	b8 00 00 00 00       	mov    $0x0,%eax
    1a50:	48 81 c4 28 a5 00 00 	add    $0xa528,%rsp
    1a57:	5b                   	pop    %rbx
    1a58:	5d                   	pop    %rbp
    1a59:	41 5c                	pop    %r12
    1a5b:	41 5d                	pop    %r13
    1a5d:	41 5e                	pop    %r14
    1a5f:	41 5f                	pop    %r15
    1a61:	c3                   	ret
    1a62:	48 8b 4f 08          	mov    0x8(%rdi),%rcx
    1a66:	48 8d bc 24 20 85 00 	lea    0x8520(%rsp),%rdi
    1a6d:	00 
    1a6e:	48 83 ec 08          	sub    $0x8,%rsp
    1a72:	50                   	push   %rax
    1a73:	4c 8b 4b 20          	mov    0x20(%rbx),%r9
    1a77:	4c 8b 43 58          	mov    0x58(%rbx),%r8
    1a7b:	48 8d 15 66 58 00 00 	lea    0x5866(%rip),%rdx        # 72e8 <_fini+0x125c>
    1a82:	be 00 20 00 00       	mov    $0x2000,%esi
    1a87:	b8 00 00 00 00       	mov    $0x0,%eax
    1a8c:	e8 1f f6 ff ff       	call   10b0 <snprintf@plt>
    1a91:	48 be 68 6f 73 74 3b 	movabs $0x612d783b74736f68,%rsi
    1a98:	78 2d 61 
    1a9b:	48 bf 6d 7a 2d 63 6f 	movabs $0x65746e6f632d7a6d,%rdi
    1aa2:	6e 74 65 
    1aa5:	48 89 b4 24 30 84 00 	mov    %rsi,0x8430(%rsp)
    1aac:	00 
    1aad:	48 89 bc 24 38 84 00 	mov    %rdi,0x8438(%rsp)
    1ab4:	00 
    1ab5:	48 be 6e 74 2d 73 68 	movabs $0x35326168732d746e,%rsi
    1abc:	61 32 35 
    1abf:	48 bf 36 3b 78 2d 61 	movabs $0x2d7a6d612d783b36,%rdi
    1ac6:	6d 7a 2d 
    1ac9:	48 89 b4 24 40 84 00 	mov    %rsi,0x8440(%rsp)
    1ad0:	00 
    1ad1:	48 89 bc 24 48 84 00 	mov    %rdi,0x8448(%rsp)
    1ad8:	00 
    1ad9:	48 be 64 61 74 65 3b 	movabs $0x612d783b65746164,%rsi
    1ae0:	78 2d 61 
    1ae3:	48 bf 6d 7a 2d 73 65 	movabs $0x72756365732d7a6d,%rdi
    1aea:	63 75 72 
    1aed:	48 89 b4 24 50 84 00 	mov    %rsi,0x8450(%rsp)
    1af4:	00 
    1af5:	48 89 bc 24 58 84 00 	mov    %rdi,0x8458(%rsp)
    1afc:	00 
    1afd:	48 b9 69 74 79 2d 74 	movabs $0x656b6f742d797469,%rcx
    1b04:	6f 6b 65 
    1b07:	48 89 8c 24 60 84 00 	mov    %rcx,0x8460(%rsp)
    1b0e:	00 
    1b0f:	66 c7 84 24 68 84 00 	movw   $0x6e,0x8468(%rsp)
    1b16:	00 6e 00 
    1b19:	48 83 c4 10          	add    $0x10,%rsp
    1b1d:	e9 f8 fc ff ff       	jmp    181a <pure_sign_request+0xae>
    1b22:	48 89 ef             	mov    %rbp,%rdi
    1b25:	e8 16 f5 ff ff       	call   1040 <free@plt>
    1b2a:	b8 ff ff ff ff       	mov    $0xffffffff,%eax
    1b2f:	e9 1c ff ff ff       	jmp    1a50 <pure_sign_request+0x2e4>
    1b34:	b8 ff ff ff ff       	mov    $0xffffffff,%eax
    1b39:	e9 12 ff ff ff       	jmp    1a50 <pure_sign_request+0x2e4>
    1b3e:	b8 ff ff ff ff       	mov    $0xffffffff,%eax
    1b43:	e9 08 ff ff ff       	jmp    1a50 <pure_sign_request+0x2e4>
    1b48:	b8 ff ff ff ff       	mov    $0xffffffff,%eax
    1b4d:	e9 fe fe ff ff       	jmp    1a50 <pure_sign_request+0x2e4>
    1b52:	b8 ff ff ff ff       	mov    $0xffffffff,%eax
    1b57:	e9 f4 fe ff ff       	jmp    1a50 <pure_sign_request+0x2e4>
    1b5c:	b8 ff ff ff ff       	mov    $0xffffffff,%eax
    1b61:	e9 ea fe ff ff       	jmp    1a50 <pure_sign_request+0x2e4>

Disassembly of section .fini:
