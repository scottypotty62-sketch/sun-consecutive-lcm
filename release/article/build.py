"""Build the preprint with running headers. Python 3, pypdf, reportlab, TeX Live."""
from io import BytesIO
from pathlib import Path
from subprocess import run
import os,sys
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from pypdf import PdfReader, PdfWriter

os.chdir(Path(__file__).resolve().parent)
name='Sun_LCM_Revision'
cmd=[os.getenv('PDFLATEX','pdflatex'),'-halt-on-error','-interaction=nonstopmode',
     '-jobname=body',r'\def\WithRunningHead{1}\input{'+name+'.tex}']
for i in range(2):
    result=run(cmd,stdout=-1,stderr=-2,text=True)
    if result.returncode:
        print(result.stdout[-1500:]);sys.exit(result.returncode)
issues=[s for s in result.stdout.splitlines() if 'Overfull' in s or 'undefined' in s]
if issues:raise ValueError(issues)
reader=PdfReader('body.pdf')
pages=len(reader.pages)
out=PdfWriter()
out.clone_document_from_reader(reader)
for j,page in enumerate(out.pages,1):
    buf=BytesIO()
    c=Canvas(buf,pagesize=(612,792),invariant=True)
    ink=HexColor('#152E42'); accent=HexColor('#106663')
    quiet=HexColor('#446074'); pale=HexColor('#BFD4D4')
    c.setLineWidth(.55)
    if j!=1:
        c.setStrokeColor(pale);c.line(73.44,741,538.56,741)
        c.setFillColor(accent);c.setFont('Helvetica-Bold',8)
        c.drawString(73.44,750,'CONSECUTIVE-PRODUCT LCM')
        c.setFillColor(quiet);c.setFont('Helvetica',8.5)
        c.drawRightString(538.56,750,'S. Patterson   /   29 December 2026')
    c.setStrokeColor(pale);c.line(73.44,49,538.56,49)
    c.setFillColor(quiet);c.setFont('Helvetica',8.6)
    c.drawString(73.44,34,'S. Patterson     /     CC BY 4.0     /     AI-assisted research')
    c.setFillColor(ink);c.setFont('Helvetica-Bold',8.5)
    c.drawRightString(538.56,34,f'{j}   /   {pages}')
    c.showPage();c.save()
    page.merge_page(PdfReader(buf).pages[0])
    page.compress_content_streams()
out.write(name+'.pdf')
print(name+'.pdf',pages,'pages')
