
/w/target/pin/liblean_s3.so:     file format elf64-x86-64


Disassembly of section .init:

Disassembly of section .plt:

Disassembly of section .text:

00000000000020aa <Java_io_leans3_LeanS3Transport_writeNative>:
    20aa:	41 57                	push   %r15
    20ac:	41 56                	push   %r14
    20ae:	41 55                	push   %r13
    20b0:	41 54                	push   %r12
    20b2:	55                   	push   %rbp
    20b3:	53                   	push   %rbx
    20b4:	48 81 ec 38 02 00 00 	sub    $0x238,%rsp
    20bb:	48 89 fb             	mov    %rdi,%rbx
    20be:	48 89 d6             	mov    %rdx,%rsi
    20c1:	49 89 cd             	mov    %rcx,%r13
    20c4:	4d 89 c7             	mov    %r8,%r15
    20c7:	4c 89 cd             	mov    %r9,%rbp
    20ca:	e8 19 ff ff ff       	call   1fe8 <jarg>
    20cf:	49 89 c4             	mov    %rax,%r12
    20d2:	4c 89 ee             	mov    %r13,%rsi
    20d5:	48 89 df             	mov    %rbx,%rdi
    20d8:	e8 0b ff ff ff       	call   1fe8 <jarg>
    20dd:	49 89 c5             	mov    %rax,%r13
    20e0:	48 89 ee             	mov    %rbp,%rsi
    20e3:	48 89 df             	mov    %rbx,%rdi
    20e6:	e8 fd fe ff ff       	call   1fe8 <jarg>
    20eb:	48 89 c5             	mov    %rax,%rbp
    20ee:	48 8b b4 24 70 02 00 	mov    0x270(%rsp),%rsi
    20f5:	00 
    20f6:	48 89 df             	mov    %rbx,%rdi
    20f9:	e8 32 fe ff ff       	call   1f30 <jstr>
    20fe:	49 89 c6             	mov    %rax,%r14
    2101:	48 8b 03             	mov    (%rbx),%rax
    2104:	48 89 df             	mov    %rbx,%rdi
    2107:	ff 90 20 07 00 00    	call   *0x720(%rax)
    210d:	48 c7 44 24 08 00 00 	movq   $0x0,0x8(%rsp)
    2114:	00 00 
    2116:	84 c0                	test   %al,%al
    2118:	74 3c                	je     2156 <Java_io_leans3_LeanS3Transport_writeNative+0xac>
    211a:	48 8b 7c 24 08       	mov    0x8(%rsp),%rdi
    211f:	e8 1c ef ff ff       	call   1040 <free@plt>
    2124:	4c 89 e7             	mov    %r12,%rdi
    2127:	e8 14 ef ff ff       	call   1040 <free@plt>
    212c:	4c 89 ef             	mov    %r13,%rdi
    212f:	e8 0c ef ff ff       	call   1040 <free@plt>
    2134:	48 89 ef             	mov    %rbp,%rdi
    2137:	e8 04 ef ff ff       	call   1040 <free@plt>
    213c:	4c 89 f7             	mov    %r14,%rdi
    213f:	e8 fc ee ff ff       	call   1040 <free@plt>
    2144:	48 81 c4 38 02 00 00 	add    $0x238,%rsp
    214b:	5b                   	pop    %rbx
    214c:	5d                   	pop    %rbp
    214d:	41 5c                	pop    %r12
    214f:	41 5d                	pop    %r13
    2151:	41 5e                	pop    %r14
    2153:	41 5f                	pop    %r15
    2155:	c3                   	ret
    2156:	4c 89 f1             	mov    %r14,%rcx
    2159:	48 89 ea             	mov    %rbp,%rdx
    215c:	4c 89 ee             	mov    %r13,%rsi
    215f:	4c 89 e7             	mov    %r12,%rdi
    2162:	e8 04 f4 ff ff       	call   156b <build_url>
    2167:	48 89 44 24 08       	mov    %rax,0x8(%rsp)
    216c:	48 8b 03             	mov    (%rbx),%rax
    216f:	4c 89 7c 24 10       	mov    %r15,0x10(%rsp)
    2174:	4c 89 fe             	mov    %r15,%rsi
    2177:	48 89 df             	mov    %rbx,%rdi
    217a:	ff 90 30 07 00 00    	call   *0x730(%rax)
    2180:	49 89 c7             	mov    %rax,%r15
    2183:	48 8b 03             	mov    (%rbx),%rax
    2186:	48 8b 74 24 10       	mov    0x10(%rsp),%rsi
    218b:	48 89 df             	mov    %rbx,%rdi
    218e:	ff 90 38 07 00 00    	call   *0x738(%rax)
    2194:	48 89 44 24 10       	mov    %rax,0x10(%rsp)
    2199:	4d 85 ff             	test   %r15,%r15
    219c:	0f 84 5e 01 00 00    	je     2300 <Java_io_leans3_LeanS3Transport_writeNative+0x256>
    21a2:	48 c7 84 24 e0 01 00 	movq   $0x0,0x1e0(%rsp)
    21a9:	00 00 00 00 00 
    21ae:	48 c7 84 24 e8 01 00 	movq   $0x0,0x1e8(%rsp)
    21b5:	00 00 00 00 00 
    21ba:	48 c7 84 24 f0 01 00 	movq   $0x0,0x1f0(%rsp)
    21c1:	00 00 00 00 00 
    21c6:	48 c7 84 24 f8 01 00 	movq   $0x0,0x1f8(%rsp)
    21cd:	00 00 00 00 00 
    21d2:	48 c7 84 24 00 02 00 	movq   $0x0,0x200(%rsp)
    21d9:	00 00 00 00 00 
    21de:	48 c7 84 24 08 02 00 	movq   $0x0,0x208(%rsp)
    21e5:	00 00 00 00 00 
    21ea:	48 c7 84 24 10 02 00 	movq   $0x0,0x210(%rsp)
    21f1:	00 00 00 00 00 
    21f6:	48 c7 84 24 18 02 00 	movq   $0x0,0x218(%rsp)
    21fd:	00 00 00 00 00 
    2202:	c6 84 24 20 02 00 00 	movb   $0x0,0x220(%rsp)
    2209:	00 
    220a:	48 8d 44 24 30       	lea    0x30(%rsp),%rax
    220f:	8b 54 24 10          	mov    0x10(%rsp),%edx
    2213:	4c 89 fe             	mov    %r15,%rsi
    2216:	48 89 44 24 18       	mov    %rax,0x18(%rsp)
    221b:	48 89 c7             	mov    %rax,%rdi
    221e:	e8 db 3a 00 00       	call   5cfe <Hacl_Hash_SHA2_hash_256>
    2223:	48 8b 4c 24 18       	mov    0x18(%rsp),%rcx
    2228:	48 8d 94 24 e1 01 00 	lea    0x1e1(%rsp),%rdx
    222f:	00 
    2230:	4c 8d 44 24 50       	lea    0x50(%rsp),%r8
    2235:	48 8d 3d b4 51 00 00 	lea    0x51b4(%rip),%rdi        # 73f0 <H.0>
    223c:	0f b6 01             	movzbl (%rcx),%eax
    223f:	89 c6                	mov    %eax,%esi
    2241:	40 c0 ee 04          	shr    $0x4,%sil
    2245:	83 e6 0f             	and    $0xf,%esi
    2248:	0f b6 34 37          	movzbl (%rdi,%rsi,1),%esi
    224c:	40 88 72 ff          	mov    %sil,-0x1(%rdx)
    2250:	83 e0 0f             	and    $0xf,%eax
    2253:	0f b6 04 07          	movzbl (%rdi,%rax,1),%eax
    2257:	88 02                	mov    %al,(%rdx)
    2259:	48 83 c1 01          	add    $0x1,%rcx
    225d:	48 83 c2 02          	add    $0x2,%rdx
    2261:	4c 39 c1             	cmp    %r8,%rcx
    2264:	75 d6                	jne    223c <Java_io_leans3_LeanS3Transport_writeNative+0x192>
    2266:	4c 89 bc 24 c0 01 00 	mov    %r15,0x1c0(%rsp)
    226d:	00 
    226e:	48 8b 44 24 10       	mov    0x10(%rsp),%rax
    2273:	48 89 84 24 c8 01 00 	mov    %rax,0x1c8(%rsp)
    227a:	00 
    227b:	48 c7 84 24 d0 01 00 	movq   $0x0,0x1d0(%rsp)
    2282:	00 00 00 00 00 
    2287:	4c 8d bc 24 c0 00 00 	lea    0xc0(%rsp),%r15
    228e:	00 
    228f:	4d 89 f0             	mov    %r14,%r8
    2292:	48 89 e9             	mov    %rbp,%rcx
    2295:	4c 89 e2             	mov    %r12,%rdx
    2298:	be 00 01 00 00       	mov    $0x100,%esi
    229d:	4c 89 ff             	mov    %r15,%rdi
    22a0:	e8 84 fd ff ff       	call   2029 <build_host>
    22a5:	4c 89 ff             	mov    %r15,%rdi
    22a8:	e8 bb 01 00 00       	call   2468 <curl_pool_acquire>
    22ad:	49 89 c7             	mov    %rax,%r15
    22b0:	48 c7 84 24 b8 00 00 	movq   $0x0,0xb8(%rsp)
    22b7:	00 00 00 00 00 
    22bc:	48 8d 94 24 b8 00 00 	lea    0xb8(%rsp),%rdx
    22c3:	00 
    22c4:	48 8d 84 24 e0 01 00 	lea    0x1e0(%rsp),%rax
    22cb:	00 
    22cc:	50                   	push   %rax
    22cd:	55                   	push   %rbp
    22ce:	4d 89 e9             	mov    %r13,%r9
    22d1:	4d 89 e0             	mov    %r12,%r8
    22d4:	48 8d 0d 04 4f 00 00 	lea    0x4f04(%rip),%rcx        # 71df <_fini+0x1153>
    22db:	4c 89 fe             	mov    %r15,%rsi
    22de:	48 89 df             	mov    %rbx,%rdi
    22e1:	e8 1e f9 ff ff       	call   1c04 <sign_and_apply_headers>
    22e6:	48 83 c4 10          	add    $0x10,%rsp
    22ea:	85 c0                	test   %eax,%eax
    22ec:	74 26                	je     2314 <Java_io_leans3_LeanS3Transport_writeNative+0x26a>
    22ee:	48 8b bc 24 b8 00 00 	mov    0xb8(%rsp),%rdi
    22f5:	00 
    22f6:	e8 c5 ee ff ff       	call   11c0 <curl_slist_free_all@plt>
    22fb:	e9 1a fe ff ff       	jmp    211a <Java_io_leans3_LeanS3Transport_writeNative+0x70>
    2300:	48 8d 35 b9 4f 00 00 	lea    0x4fb9(%rip),%rsi        # 72c0 <_fini+0x1234>
    2307:	48 89 df             	mov    %rbx,%rdi
    230a:	e8 ed fb ff ff       	call   1efc <jthrow>
    230f:	e9 06 fe ff ff       	jmp    211a <Java_io_leans3_LeanS3Transport_writeNative+0x70>
    2314:	48 8b 54 24 08       	mov    0x8(%rsp),%rdx
    2319:	be 12 27 00 00       	mov    $0x2712,%esi
    231e:	4c 89 ff             	mov    %r15,%rdi
    2321:	e8 aa ee ff ff       	call   11d0 <curl_easy_setopt@plt>
    2326:	ba 01 00 00 00       	mov    $0x1,%edx
    232b:	be 2e 00 00 00       	mov    $0x2e,%esi
    2330:	4c 89 ff             	mov    %r15,%rdi
    2333:	b8 00 00 00 00       	mov    $0x0,%eax
    2338:	e8 93 ee ff ff       	call   11d0 <curl_easy_setopt@plt>
    233d:	48 8b 94 24 b8 00 00 	mov    0xb8(%rsp),%rdx
    2344:	00 
    2345:	be 27 27 00 00       	mov    $0x2727,%esi
    234a:	4c 89 ff             	mov    %r15,%rdi
    234d:	b8 00 00 00 00       	mov    $0x0,%eax
    2352:	e8 79 ee ff ff       	call   11d0 <curl_easy_setopt@plt>
    2357:	48 8d 15 cf 00 00 00 	lea    0xcf(%rip),%rdx        # 242d <src_read>
    235e:	be 2c 4e 00 00       	mov    $0x4e2c,%esi
    2363:	4c 89 ff             	mov    %r15,%rdi
    2366:	b8 00 00 00 00       	mov    $0x0,%eax
    236b:	e8 60 ee ff ff       	call   11d0 <curl_easy_setopt@plt>
    2370:	48 8d 94 24 c0 01 00 	lea    0x1c0(%rsp),%rdx
    2377:	00 
    2378:	be 19 27 00 00       	mov    $0x2719,%esi
    237d:	4c 89 ff             	mov    %r15,%rdi
    2380:	b8 00 00 00 00       	mov    $0x0,%eax
    2385:	e8 46 ee ff ff       	call   11d0 <curl_easy_setopt@plt>
    238a:	48 8b 54 24 10       	mov    0x10(%rsp),%rdx
    238f:	be a3 75 00 00       	mov    $0x75a3,%esi
    2394:	4c 89 ff             	mov    %r15,%rdi
    2397:	b8 00 00 00 00       	mov    $0x0,%eax
    239c:	e8 2f ee ff ff       	call   11d0 <curl_easy_setopt@plt>
    23a1:	4c 89 ff             	mov    %r15,%rdi
    23a4:	e8 c7 ec ff ff       	call   1070 <curl_easy_perform@plt>
    23a9:	85 c0                	test   %eax,%eax
    23ab:	74 17                	je     23c4 <Java_io_leans3_LeanS3Transport_writeNative+0x31a>
    23ad:	89 c7                	mov    %eax,%edi
    23af:	e8 cc ed ff ff       	call   1180 <curl_easy_strerror@plt>
    23b4:	48 89 c6             	mov    %rax,%rsi
    23b7:	48 89 df             	mov    %rbx,%rdi
    23ba:	e8 3d fb ff ff       	call   1efc <jthrow>
    23bf:	e9 2a ff ff ff       	jmp    22ee <Java_io_leans3_LeanS3Transport_writeNative+0x244>
    23c4:	48 c7 44 24 28 00 00 	movq   $0x0,0x28(%rsp)
    23cb:	00 00 
    23cd:	48 8d 54 24 28       	lea    0x28(%rsp),%rdx
    23d2:	be 02 00 20 00       	mov    $0x200002,%esi
    23d7:	4c 89 ff             	mov    %r15,%rdi
    23da:	b8 00 00 00 00       	mov    $0x0,%eax
    23df:	e8 7c ec ff ff       	call   1060 <curl_easy_getinfo@plt>
    23e4:	4c 8b 44 24 28       	mov    0x28(%rsp),%r8
    23e9:	4c 89 c0             	mov    %r8,%rax
    23ec:	48 83 e0 fb          	and    $0xfffffffffffffffb,%rax
    23f0:	48 3d c8 00 00 00    	cmp    $0xc8,%rax
    23f6:	0f 84 f2 fe ff ff    	je     22ee <Java_io_leans3_LeanS3Transport_writeNative+0x244>
    23fc:	4c 8d 7c 24 30       	lea    0x30(%rsp),%r15
    2401:	4c 89 e9             	mov    %r13,%rcx
    2404:	48 8d 15 d8 4d 00 00 	lea    0x4dd8(%rip),%rdx        # 71e3 <_fini+0x1157>
    240b:	be 80 00 00 00       	mov    $0x80,%esi
    2410:	4c 89 ff             	mov    %r15,%rdi
    2413:	b8 00 00 00 00       	mov    $0x0,%eax
    2418:	e8 93 ec ff ff       	call   10b0 <snprintf@plt>
    241d:	4c 89 fe             	mov    %r15,%rsi
    2420:	48 89 df             	mov    %rbx,%rdi
    2423:	e8 d4 fa ff ff       	call   1efc <jthrow>
    2428:	e9 c1 fe ff ff       	jmp    22ee <Java_io_leans3_LeanS3Transport_writeNative+0x244>

Disassembly of section .fini:
