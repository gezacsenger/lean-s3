#!/usr/bin/env python3
"""Run after `gradle test jar shadowJar`: fails if a test that needs the native library
was skipped or a jar lacks the library."""
import sys
import xml.etree.ElementTree as ET
import zipfile
from pathlib import Path

BUILD = Path(__file__).resolve().parent / "build"
errors = []

for name in ("LeanS3UploadTest", "LeanS3FileIOTest", "LeanS3RetryTest"):
    suite = ET.parse(BUILD / f"test-results/test/TEST-io.leans3.{name}.xml").getroot()
    if int(suite.get("tests")) == 0 or int(suite.get("skipped")) != 0:
        errors.append(f"{name}: {suite.get('tests')} found, {suite.get('skipped')} skipped")

jars = sorted((BUILD / "libs").glob("*.jar"))
if len(jars) != 2:
    errors.append(f"expected 2 jars, found {[j.name for j in jars]}")
for jar in jars:
    names = zipfile.ZipFile(jar).namelist()
    if not {"native/liblean_s3.so", "native/liblean_s3.dylib"} & set(names):
        errors.append(f"{jar.name} has no native library")

print("\n".join(errors) or "java build: ok")
sys.exit(bool(errors))
