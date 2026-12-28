
/w/target/pin/liblean_s3.so:     file format elf64-x86-64


Disassembly of section .init:

Disassembly of section .plt:

Disassembly of section .text:

0000000000001240 <Java_io_leans3_LeanS3Transport_readRangeNative>:
    1240:	41 57                	push   %r15
    1242:	41 56                	push   %r14
    1244:	41 55                	push   %r13
    1246:	41 54                	push   %r12
    1248:	55                   	push   %rbp
    1249:	53                   	push   %rbx
    124a:	48 81 ec 28 02 00 00 	sub    $0x228,%rsp
    1251:	48 89 fb             	mov    %rdi,%rbx
    1254:	48 89 d6             	mov    %rdx,%rsi
    1257:	48 89 cd             	mov    %rcx,%rbp
    125a:	4c 89 44 24 10       	mov    %r8,0x10(%rsp)
    125f:	4d 89 cf             	mov    %r9,%r15
    1262:	e8 81 0d 00 00       	call   1fe8 <jarg>
    1267:	49 89 c4             	mov    %rax,%r12
    126a:	48 89 ee             	mov    %rbp,%rsi
    126d:	48 89 df             	mov    %rbx,%rdi
    1270:	e8 73 0d 00 00       	call   1fe8 <jarg>
    1275:	49 89 c5             	mov    %rax,%r13
    1278:	48 8b b4 24 60 02 00 	mov    0x260(%rsp),%rsi
    127f:	00 
    1280:	48 89 df             	mov    %rbx,%rdi
    1283:	e8 60 0d 00 00       	call   1fe8 <jarg>
    1288:	48 89 c5             	mov    %rax,%rbp
    128b:	48 8b b4 24 68 02 00 	mov    0x268(%rsp),%rsi
    1292:	00 
    1293:	48 89 df             	mov    %rbx,%rdi
    1296:	e8 95 0c 00 00       	call   1f30 <jstr>
    129b:	49 89 c6             	mov    %rax,%r14
    129e:	48 c7 84 24 00 02 00 	movq   $0x0,0x200(%rsp)
    12a5:	00 00 00 00 00 
    12aa:	48 c7 84 24 08 02 00 	movq   $0x0,0x208(%rsp)
    12b1:	00 00 00 00 00 
    12b6:	48 c7 84 24 10 02 00 	movq   $0x0,0x210(%rsp)
    12bd:	00 00 00 00 00 
    12c2:	48 8b 03             	mov    (%rbx),%rax
    12c5:	48 89 df             	mov    %rbx,%rdi
    12c8:	ff 90 20 07 00 00    	call   *0x720(%rax)
    12ce:	48 c7 44 24 08 00 00 	movq   $0x0,0x8(%rsp)
    12d5:	00 00 
    12d7:	84 c0                	test   %al,%al
    12d9:	74 43                	je     131e <Java_io_leans3_LeanS3Transport_readRangeNative+0xde>
    12db:	48 8b 7c 24 08       	mov    0x8(%rsp),%rdi
    12e0:	e8 5b fd ff ff       	call   1040 <free@plt>
    12e5:	4c 89 e7             	mov    %r12,%rdi
    12e8:	e8 53 fd ff ff       	call   1040 <free@plt>
    12ed:	4c 89 ef             	mov    %r13,%rdi
    12f0:	e8 4b fd ff ff       	call   1040 <free@plt>
    12f5:	48 89 ef             	mov    %rbp,%rdi
    12f8:	e8 43 fd ff ff       	call   1040 <free@plt>
    12fd:	4c 89 f7             	mov    %r14,%rdi
    1300:	e8 3b fd ff ff       	call   1040 <free@plt>
    1305:	8b 84 24 10 02 00 00 	mov    0x210(%rsp),%eax
    130c:	48 81 c4 28 02 00 00 	add    $0x228,%rsp
    1313:	5b                   	pop    %rbx
    1314:	5d                   	pop    %rbp
    1315:	41 5c                	pop    %r12
    1317:	41 5d                	pop    %r13
    1319:	41 5e                	pop    %r14
    131b:	41 5f                	pop    %r15
    131d:	c3                   	ret
    131e:	4c 89 f1             	mov    %r14,%rcx
    1321:	48 89 ea             	mov    %rbp,%rdx
    1324:	4c 89 ee             	mov    %r13,%rsi
    1327:	4c 89 e7             	mov    %r12,%rdi
    132a:	e8 3c 02 00 00       	call   156b <build_url>
    132f:	48 89 44 24 08       	mov    %rax,0x8(%rsp)
    1334:	48 8b 03             	mov    (%rbx),%rax
    1337:	4c 89 fe             	mov    %r15,%rsi
    133a:	48 89 df             	mov    %rbx,%rdi
    133d:	ff 90 30 07 00 00    	call   *0x730(%rax)
    1343:	48 89 44 24 18       	mov    %rax,0x18(%rsp)
    1348:	48 8b 03             	mov    (%rbx),%rax
    134b:	4c 89 fe             	mov    %r15,%rsi
    134e:	48 89 df             	mov    %rbx,%rdi
    1351:	ff 90 38 07 00 00    	call   *0x738(%rax)
    1357:	49 89 c7             	mov    %rax,%r15
    135a:	48 8b 44 24 18       	mov    0x18(%rsp),%rax
    135f:	48 89 84 24 00 02 00 	mov    %rax,0x200(%rsp)
    1366:	00 
    1367:	48 85 c0             	test   %rax,%rax
    136a:	0f 84 bc 00 00 00    	je     142c <Java_io_leans3_LeanS3Transport_readRangeNative+0x1ec>
    1370:	4d 85 ff             	test   %r15,%r15
    1373:	0f 8e b3 00 00 00    	jle    142c <Java_io_leans3_LeanS3Transport_readRangeNative+0x1ec>
    1379:	4c 89 bc 24 08 02 00 	mov    %r15,0x208(%rsp)
    1380:	00 
    1381:	48 8d 84 24 00 01 00 	lea    0x100(%rsp),%rax
    1388:	00 
    1389:	4d 89 f0             	mov    %r14,%r8
    138c:	48 89 e9             	mov    %rbp,%rcx
    138f:	4c 89 e2             	mov    %r12,%rdx
    1392:	be 00 01 00 00       	mov    $0x100,%esi
    1397:	48 89 44 24 18       	mov    %rax,0x18(%rsp)
    139c:	48 89 c7             	mov    %rax,%rdi
    139f:	e8 85 0c 00 00       	call   2029 <build_host>
    13a4:	48 8b 7c 24 18       	mov    0x18(%rsp),%rdi
    13a9:	e8 ba 10 00 00       	call   2468 <curl_pool_acquire>
    13ae:	48 89 44 24 18       	mov    %rax,0x18(%rsp)
    13b3:	48 c7 84 24 f8 00 00 	movq   $0x0,0xf8(%rsp)
    13ba:	00 00 00 00 00 
    13bf:	48 8d bc 24 b0 00 00 	lea    0xb0(%rsp),%rdi
    13c6:	00 
    13c7:	48 8b 4c 24 10       	mov    0x10(%rsp),%rcx
    13cc:	4d 8d 44 0f ff       	lea    -0x1(%r15,%rcx,1),%r8
    13d1:	48 8d 15 db 5d 00 00 	lea    0x5ddb(%rip),%rdx        # 71b3 <_fini+0x1127>
    13d8:	be 40 00 00 00       	mov    $0x40,%esi
    13dd:	b8 00 00 00 00       	mov    $0x0,%eax
    13e2:	e8 c9 fc ff ff       	call   10b0 <snprintf@plt>
    13e7:	48 8d 94 24 f8 00 00 	lea    0xf8(%rsp),%rdx
    13ee:	00 
    13ef:	48 8d 0d 6a 60 00 00 	lea    0x606a(%rip),%rcx        # 7460 <EMPTY_SHA256>
    13f6:	51                   	push   %rcx
    13f7:	55                   	push   %rbp
    13f8:	4d 89 e9             	mov    %r13,%r9
    13fb:	4d 89 e0             	mov    %r12,%r8
    13fe:	48 8d 0d c5 5d 00 00 	lea    0x5dc5(%rip),%rcx        # 71ca <_fini+0x113e>
    1405:	48 8b 74 24 28       	mov    0x28(%rsp),%rsi
    140a:	48 89 df             	mov    %rbx,%rdi
    140d:	e8 f2 07 00 00       	call   1c04 <sign_and_apply_headers>
    1412:	48 83 c4 10          	add    $0x10,%rsp
    1416:	85 c0                	test   %eax,%eax
    1418:	74 26                	je     1440 <Java_io_leans3_LeanS3Transport_readRangeNative+0x200>
    141a:	48 8b bc 24 f8 00 00 	mov    0xf8(%rsp),%rdi
    1421:	00 
    1422:	e8 99 fd ff ff       	call   11c0 <curl_slist_free_all@plt>
    1427:	e9 af fe ff ff       	jmp    12db <Java_io_leans3_LeanS3Transport_readRangeNative+0x9b>
    142c:	48 8d 35 55 5e 00 00 	lea    0x5e55(%rip),%rsi        # 7288 <_fini+0x11fc>
    1433:	48 89 df             	mov    %rbx,%rdi
    1436:	e8 c1 0a 00 00       	call   1efc <jthrow>
    143b:	e9 9b fe ff ff       	jmp    12db <Java_io_leans3_LeanS3Transport_readRangeNative+0x9b>
    1440:	48 8d b4 24 b0 00 00 	lea    0xb0(%rsp),%rsi
    1447:	00 
    1448:	48 8b bc 24 f8 00 00 	mov    0xf8(%rsp),%rdi
    144f:	00 
    1450:	e8 3b fc ff ff       	call   1090 <curl_slist_append@plt>
    1455:	49 89 c7             	mov    %rax,%r15
    1458:	48 85 c0             	test   %rax,%rax
    145b:	0f 84 91 00 00 00    	je     14f2 <Java_io_leans3_LeanS3Transport_readRangeNative+0x2b2>
    1461:	48 89 84 24 f8 00 00 	mov    %rax,0xf8(%rsp)
    1468:	00 
    1469:	48 8b 54 24 08       	mov    0x8(%rsp),%rdx
    146e:	be 12 27 00 00       	mov    $0x2712,%esi
    1473:	48 8b 7c 24 18       	mov    0x18(%rsp),%rdi
    1478:	b8 00 00 00 00       	mov    $0x0,%eax
    147d:	e8 4e fd ff ff       	call   11d0 <curl_easy_setopt@plt>
    1482:	4c 89 fa             	mov    %r15,%rdx
    1485:	be 27 27 00 00       	mov    $0x2727,%esi
    148a:	4c 8b 7c 24 18       	mov    0x18(%rsp),%r15
    148f:	4c 89 ff             	mov    %r15,%rdi
    1492:	b8 00 00 00 00       	mov    $0x0,%eax
    1497:	e8 34 fd ff ff       	call   11d0 <curl_easy_setopt@plt>
    149c:	48 8d 15 c2 15 00 00 	lea    0x15c2(%rip),%rdx        # 2a65 <sink_write>
    14a3:	be 2b 4e 00 00       	mov    $0x4e2b,%esi
    14a8:	4c 89 ff             	mov    %r15,%rdi
    14ab:	b8 00 00 00 00       	mov    $0x0,%eax
    14b0:	e8 1b fd ff ff       	call   11d0 <curl_easy_setopt@plt>
    14b5:	48 8d 94 24 00 02 00 	lea    0x200(%rsp),%rdx
    14bc:	00 
    14bd:	be 11 27 00 00       	mov    $0x2711,%esi
    14c2:	4c 89 ff             	mov    %r15,%rdi
    14c5:	b8 00 00 00 00       	mov    $0x0,%eax
    14ca:	e8 01 fd ff ff       	call   11d0 <curl_easy_setopt@plt>
    14cf:	4c 89 ff             	mov    %r15,%rdi
    14d2:	e8 99 fb ff ff       	call   1070 <curl_easy_perform@plt>
    14d7:	85 c0                	test   %eax,%eax
    14d9:	74 2b                	je     1506 <Java_io_leans3_LeanS3Transport_readRangeNative+0x2c6>
    14db:	89 c7                	mov    %eax,%edi
    14dd:	e8 9e fc ff ff       	call   1180 <curl_easy_strerror@plt>
    14e2:	48 89 c6             	mov    %rax,%rsi
    14e5:	48 89 df             	mov    %rbx,%rdi
    14e8:	e8 0f 0a 00 00       	call   1efc <jthrow>
    14ed:	e9 28 ff ff ff       	jmp    141a <Java_io_leans3_LeanS3Transport_readRangeNative+0x1da>
    14f2:	48 8d 35 1b 5b 00 00 	lea    0x5b1b(%rip),%rsi        # 7014 <_fini+0xf88>
    14f9:	48 89 df             	mov    %rbx,%rdi
    14fc:	e8 fb 09 00 00       	call   1efc <jthrow>
    1501:	e9 14 ff ff ff       	jmp    141a <Java_io_leans3_LeanS3Transport_readRangeNative+0x1da>
    1506:	48 c7 44 24 28 00 00 	movq   $0x0,0x28(%rsp)
    150d:	00 00 
    150f:	48 8d 54 24 28       	lea    0x28(%rsp),%rdx
    1514:	be 02 00 20 00       	mov    $0x200002,%esi
    1519:	48 8b 7c 24 18       	mov    0x18(%rsp),%rdi
    151e:	b8 00 00 00 00       	mov    $0x0,%eax
    1523:	e8 38 fb ff ff       	call   1060 <curl_easy_getinfo@plt>
    1528:	4c 8b 44 24 28       	mov    0x28(%rsp),%r8
    152d:	49 81 f8 ce 00 00 00 	cmp    $0xce,%r8
    1534:	0f 84 e0 fe ff ff    	je     141a <Java_io_leans3_LeanS3Transport_readRangeNative+0x1da>
    153a:	4c 8d 7c 24 30       	lea    0x30(%rsp),%r15
    153f:	4c 89 e9             	mov    %r13,%rcx
    1542:	48 8d 15 85 5c 00 00 	lea    0x5c85(%rip),%rdx        # 71ce <_fini+0x1142>
    1549:	be 80 00 00 00       	mov    $0x80,%esi
    154e:	4c 89 ff             	mov    %r15,%rdi
    1551:	b8 00 00 00 00       	mov    $0x0,%eax
    1556:	e8 55 fb ff ff       	call   10b0 <snprintf@plt>
    155b:	4c 89 fe             	mov    %r15,%rsi
    155e:	48 89 df             	mov    %rbx,%rdi
    1561:	e8 96 09 00 00       	call   1efc <jthrow>
    1566:	e9 af fe ff ff       	jmp    141a <Java_io_leans3_LeanS3Transport_readRangeNative+0x1da>

Disassembly of section .fini:
