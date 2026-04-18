//Free Pascal port of compact by Colin L. McMaster
//Packs/unpacks archaic .C files
//Version 1.0, 18-04-2026
//License: MIT
//Author: www.xelitan.com

program compact;

{$mode objfpc}{$H+}
{$RANGECHECKS OFF}
{$OVERFLOWCHECKS OFF}

uses
  Classes, SysUtils;

const
  LNAME = 1024;
  LLEAF = 8;
  RLEAF = 4;
  SEEN  = 2;
  FBIT  = 1;
  COMPACTED = 8191; // octal 017777
  PACKEDD    = 7967; // octal 017437
  EF = 256;
  NC = 257;
  NIL_NODE = -1;
  NIL_INDEX = -1;
  MAX_NODES = 258;   // 0..257
  MAX_INDEX = 514;   // 0..513

type
  TInEntry = record
    fp: Integer;
    flags: Integer;
  end;

  TIndexRec = record
    pt: Integer;
    next: Integer;
  end;

  TNode = record
    fathFp: Integer;
    fathFlags: Integer;
    sp: array[0..1] of Integer;   // child node index or symbol
    top: array[0..1] of Integer;  // index list node index
    count: array[0..1] of Int64;
  end;

var
  inArr: array[0..257] of TInEntry;
  dir: array[0..513] of TIndexRec;
  dict: array[0..257] of TNode;
  head, flist, dirp, dirq: Integer;
  bottom: Integer;
  cfp, uncfp: TStream;
  cfpName, uncfpName: string;
  oc: Int64;
  outWord: Word;
  outBits: Integer;

function NewIndex: Integer; inline;
begin
  if flist = NIL_INDEX then
    raise Exception.Create('Out of index nodes');
  Result := flist;
  flist := dir[flist].next;
end;

procedure PutByte(f: TStream; b: Byte); inline;
begin
  f.WriteBuffer(b, SizeOf(b));
end;

function GetByte(f: TStream): Integer; inline;
var
  b: Byte;
begin
  if f.Read(b, SizeOf(b)) = SizeOf(b) then
    Result := b
  else
    Result := -1;
end;

procedure InitGlobals;
var
  j: Integer;
begin
  for j := 0 to High(inArr) do begin
    inArr[j].fp := NIL_NODE;
    inArr[j].flags := 0;
  end;
  dir[513].next := NIL_INDEX;
  head := 513;
  for j := 513 downto 1 do begin
    dirp := head;
    Dec(head);
    dir[head].next := dirp;
  end;
  bottom := 0;
  dir[dirp].pt := 0;
  dict[0].top[0] := dirp;
  dict[0].top[1] := dirp;
  dirq := dir[dirp].next;
  flist := dirq;
  inArr[EF].flags := FBIT or SEEN;
end;

procedure ResetState;
var
  j: Integer;
begin
  if dict[bottom].top[1] <> NIL_INDEX then
    dir[dict[bottom].top[1]].next := flist;
  dict[bottom].top[1] := dirp;
  flist := dirq;

  for j := 0 to 255 do begin
    inArr[j].fp := NIL_NODE;
    inArr[j].flags := 0;
  end;
  inArr[EF].fp := NIL_NODE;
  inArr[EF].flags := FBIT or SEEN;
  inArr[NC].fp := NIL_NODE;
  inArr[NC].flags := 0;
  FillChar(dict, SizeOf(dict), 0);
  bottom := 0;
  dir[dirp].pt := 0;
  dict[0].top[0] := dirp;
  dict[0].top[1] := dirp;
  dirq := dir[dirp].next;
end;

procedure InitTree(firstByte: Integer);
var
  ni: Integer;
begin
  inArr[NC].fp := 1;
  inArr[EF].fp := 1;
  dict[0].sp[0] := 1;
  bottom := 1;
  dict[1].count[0] := 1;
  dict[1].count[1] := 1;
  dict[0].count[1] := 1;

  ni := NewIndex;
  dir[dirp].next := ni;
  dict[0].top[1] := ni;
  dict[1].top[0] := ni;
  dict[1].top[1] := ni;
  dirq := ni;
  dir[dirq].next := NIL_INDEX;

  dict[0].fathFp := NIL_NODE;
  dir[dirq].pt := 0;
  dict[1].fathFp := 0;
  inArr[firstByte].fp := 0;
  inArr[firstByte].flags := FBIT or SEEN;
  inArr[NC].flags := SEEN;
  dict[0].fathFlags := RLEAF;
  dict[1].fathFlags := LLEAF or RLEAF;
  dict[0].count[0] := 2;

  dict[0].sp[1] := firstByte;
  dict[1].sp[0] := NC;
  dict[1].sp[1] := EF;
end;

procedure Exch(v, vs, x, w, ws: Integer);
begin
  if ((vs = 1) and ((dict[v].fathFlags and RLEAF) <> 0)) or
     ((vs = 0) and ((dict[v].fathFlags and LLEAF) <> 0)) then begin
    inArr[x].fp := w;
    inArr[x].flags := inArr[x].flags and (not 1);
    if ws <> 0 then
      inArr[x].flags := inArr[x].flags or ws;
  end else begin
    dict[x].fathFp := w;
    dict[x].fathFlags := dict[x].fathFlags and (not 1);
    if ws <> 0 then
      dict[x].fathFlags := dict[x].fathFlags or ws;
  end;
end;

procedure InsertSymbol(ch: Integer);
var
  pp, c, dSym, wt, qt: Integer;
begin
  c := ch;
  wt := NewIndex;
  pp := bottom;
  Inc(bottom);
  dict[bottom].fathFp := pp;
  inArr[c].flags := SEEN or FBIT;
  dict[bottom].sp[0] := dict[pp].sp[1];
  dSym := dict[bottom].sp[0];
  dict[pp].sp[1] := bottom;
  dir[wt].pt := bottom;
  inArr[c].fp := bottom;
  inArr[dSym].fp := bottom;
  dict[bottom].fathFlags := LLEAF or RLEAF or FBIT;
  dict[pp].fathFlags := dict[pp].fathFlags and (not RLEAF);
  inArr[dSym].flags := SEEN;

  dict[bottom].count[0] := dict[pp].count[1];
  qt := dict[pp].top[1];
  dict[bottom].top[0] := qt;
  dict[bottom].sp[1] := c;
  dict[bottom].count[1] := 0;
  dir[qt].next := wt;
  dict[bottom].top[1] := wt;
  dir[wt].next := NIL_INDEX;
end;

procedure UpTree(ch: Integer);
var
  r, rs, qs, ss, ts, t: Integer;
  rc, qc, sc: Int64;
  qChild, sChild: Integer;
  rt, qt, st: Integer;
  qSym, sSym: Integer;
  flagMaskR, flagMaskT: Integer;
begin
  r := inArr[ch].fp;
  rs := inArr[ch].flags and FBIT;

  repeat
    Inc(dict[r].count[rs]);
    rc := dict[r].count[rs];
    rt := dict[r].top[rs];

    while True do begin
      qs := 1 - rs;
      ss := 1 - rs;
      sChild := r + rs;
      sc := dict[sChild].count[ss];
      st := dict[sChild].top[ss];

      if rs = 1 then begin
        if r = bottom then begin
          sc := rc - 2;
          st := NIL_INDEX;
        end;
      end else if r = 0 then begin
        qc := rc + 1;
        qt := head;
        Break;
      end;

      qChild := r - qs;
      qc := dict[qChild].count[qs];
      qt := dict[qChild].top[qs];
      if rc <= qc then
        Break;

      t := dir[qt].pt;
      if rc <= dict[t].count[0] then ts := 1 else ts := 0;

      qSym := dict[t].sp[ts];
      sSym := dict[r].sp[rs];
      dict[t].sp[ts] := sSym;
      dict[r].sp[rs] := qSym;

      Exch(t, ts, qSym, r, rs);
      Exch(r, rs, sSym, t, ts);

      if rs <> 0 then flagMaskR := RLEAF else flagMaskR := LLEAF;
      if ts <> 0 then flagMaskT := RLEAF else flagMaskT := LLEAF;
      if (((dict[r].fathFlags and flagMaskR) shl rs) xor
          ((dict[t].fathFlags and flagMaskT) shl ts)) <> 0 then begin
        dict[r].fathFlags := dict[r].fathFlags xor flagMaskR;
        dict[t].fathFlags := dict[t].fathFlags xor flagMaskT;
      end;

      Inc(dict[t].count[ts]);
      Dec(dict[r].count[rs]);
      dir[qt].pt := dir[qt].pt + ts;
      r := t;
      rs := ts;
    end;

    if rc = qc then begin
      dict[r].top[rs] := qt;
      if rc > sc + 1 then begin
        dir[qt].next := st;
        dir[rt].next := flist;
        flist := rt;
      end else if st <> NIL_INDEX then
        dir[st].pt := sChild;
    end else if rc = sc + 1 then begin
      rt := NewIndex;
      dir[rt].next := st;
      dir[rt].pt := r;
      dir[qt].next := rt;
      if st <> NIL_INDEX then
        dir[st].pt := sChild;
      dict[r].top[rs] := rt;
    end;

    rs := dict[r].fathFlags and FBIT;
    r := dict[r].fathFp;
  until r = NIL_NODE;

  dirp := dir[head].next;
  dirq := dir[dirp].next;
end;

procedure WriteBit(bit: Integer); inline;
begin
  outWord := (outWord shl 1) or Word(bit and 1);
  Inc(outBits);
  if (outBits and $0F) = 0 then begin
    PutByte(cfp, (outWord shr 8) and $FF);
    PutByte(cfp, outWord and $FF);
    Inc(oc, 2);
    outBits := 0;
    outWord := 0;
  end;
end;

procedure Encode(ch: Integer);
var
  pp: Integer;
  j: Integer;
  stack: array[0..16] of Integer;
  stp: Integer;
begin
  stp := 0;
  stack[stp] := inArr[ch].flags and FBIT;
  pp := inArr[ch].fp;
  while dict[pp].fathFp <> NIL_NODE do begin
    Inc(stp);
    stack[stp] := dict[pp].fathFlags and FBIT;
    pp := dict[pp].fathFp;
  end;
  for j := stp downto 0 do
    WriteBit(stack[j]);
end;

procedure FlushBits;
begin
  if outBits <> 0 then begin
    outWord := outWord shl (16 - outBits);
    Inc(oc);
    PutByte(cfp, (outWord shr 8) and $FF);
    if outBits > 8 then begin
      Inc(oc);
      PutByte(cfp, outWord and $FF);
    end;
    outBits := 0;
    outWord := 0;
  end;
end;

function StreamSizeOf(f: TStream): Int64;
var
  p: Int64;
begin
  p := f.Position;
  Result := f.Size;
  f.Position := p;
end;

function CompressStream: Boolean;
var
  b0, b1, c, j, m: Integer;
  inputSize: Int64;
  ratioScaled: Int64;
begin
  Result := False;
  oc := 0;

  b0 := GetByte(uncfp);
  if b0 < 0 then begin
    Result := True;
    Exit;
  end;

  b1 := GetByte(uncfp);
  if b1 < 0 then begin
    PutByte(cfp, Byte(b0));
    oc := 1;
    Result := True;
    Exit;
  end;

  if ((b0 or (b1 shl 8)) and $FFFF) = COMPACTED then
    raise Exception.Create('Input is already compacted');
  if ((b0 or (b1 shl 8)) and $FFFF) = PACKEDD then
    raise Exception.Create('Input is packed; use unpack');

  PutByte(cfp, COMPACTED and $FF);
  PutByte(cfp, (COMPACTED shr 8) and $FF);
  oc := 2;

  outBits := 8;
  outWord := Word(b0);
  InitTree(b0);
  c := b1;

  while c >= 0 do begin
    if (inArr[c].flags and SEEN) <> 0 then
      Encode(c)
    else begin
      Encode(NC);
      UpTree(NC);
      InsertSymbol(c);
      m := $80;
      for j := 7 downto 0 do begin
        WriteBit(Ord((c and m) <> 0));
        m := m shr 1;
      end;
    end;
    UpTree(c);
    c := GetByte(uncfp);
  end;

  Encode(EF);
  FlushBits;

  inputSize := StreamSizeOf(uncfp);
  if oc >= inputSize then
    raise Exception.Create('Does not save bytes');

  ratioScaled := (100000 * (inputSize - oc)) div inputSize + 5;
  //WriteLn(ErrOutput, 'Compression: ', ratioScaled div 1000, '.',
  //  ((ratioScaled mod 1000) div 100), ((ratioScaled mod 100) div 10), '% -> ', cfpName);

  Result := True;
end;

function UncompressStream: Boolean;
var
  h0, h1, firstByte, c, dVal, p, m, j, b: Integer;
begin
  Result := False;

  h0 := GetByte(cfp);
  if h0 < 0 then begin
    Result := True;
    Exit;
  end;

  h1 := GetByte(cfp);
  if h1 < 0 then
    raise Exception.Create('Not a compacted file');

  if ((h0 or (h1 shl 8)) and $FFFF) <> COMPACTED then begin
    if ((h0 or (h1 shl 8)) and $FFFF) = PACKEDD then
      raise Exception.Create('File is packed; use unpack')
    else
      raise Exception.Create('Not a compacted file');
  end;

  firstByte := GetByte(cfp);
  if firstByte < 0 then begin
    Result := True;
    Exit;
  end;

  PutByte(uncfp, Byte(firstByte));
  oc := 1;
  InitTree(firstByte);

  p := 0;
  c := GetByte(cfp);
  while c >= 0 do begin
    m := $80;
    while m <> 0 do begin
      if (c and m) <> 0 then b := 1 else b := 0;
      m := m shr 1;

      if (((b = 1) and ((dict[p].fathFlags and RLEAF) <> 0)) or
          ((b = 0) and ((dict[p].fathFlags and LLEAF) <> 0))) then begin
        dVal := dict[p].sp[b];
        if dVal = EF then begin
          Result := True;
          Exit;
        end;

        if dVal = NC then begin
          UpTree(NC);
          dVal := 0;
          for j := 7 downto 0 do begin
            if m = 0 then begin
              c := GetByte(cfp);
              if c < 0 then
                raise Exception.Create('Unexpected EOF inside NC literal');
              m := $80;
            end;
            dVal := dVal shl 1;
            if (c and m) <> 0 then
              Inc(dVal);
            m := m shr 1;
          end;
          InsertSymbol(dVal);
        end;

        UpTree(dVal);
        PutByte(uncfp, Byte(dVal));
        Inc(oc);
        p := 0;
      end else
        p := dict[p].sp[b];
    end;
    c := GetByte(cfp);
  end;
end;

procedure OpenInput(const path: string; forCompressedInput: Boolean);
begin
  if forCompressedInput then begin
    cfp := TFileStream.Create(path, fmOpenRead or fmShareDenyWrite);
    cfpName := path;
  end else begin
    uncfp := TFileStream.Create(path, fmOpenRead or fmShareDenyWrite);
    uncfpName := path;
  end;
end;

procedure OpenOutput(const path: string; forCompressedOutput: Boolean);
begin
  if forCompressedOutput then begin
    cfp := TFileStream.Create(path, fmCreate);
    cfpName := path;
  end else begin
    uncfp := TFileStream.Create(path, fmCreate);
    uncfpName := path;
  end;
end;

procedure Usage;
begin
  WriteLn('Usage:');
  WriteLn('  compact_fpc -c <input> <output>   Compress');
  WriteLn('  compact_fpc -d <input> <output>   Uncompress');
end;

var
  mode, inPath, outPath: string;
  ok: Boolean;
  doCompress: Boolean;
begin
  cfp := nil;
  uncfp := nil;
  cfpName := '';
  uncfpName := '';

  try
    if ParamCount <> 3 then begin
      Usage;
      Halt(1);
    end;

    mode := ParamStr(1);
    inPath := ParamStr(2);
    outPath := ParamStr(3);

    if (mode = '-c') or (mode = '--compress') then
      doCompress := True
    else if (mode = '-d') or (mode = '--decompress') then
      doCompress := False
    else begin
      Usage;
      Halt(1);
    end;

    InitGlobals;
    ResetState;

    if doCompress then begin
      OpenInput(inPath, False);
      OpenOutput(outPath, True);
      ok := CompressStream;
    end else begin
      OpenInput(inPath, True);
      OpenOutput(outPath, False);
      ok := UncompressStream;
    end;

    FreeAndNil(cfp);
    FreeAndNil(uncfp);

    if not ok then
      Halt(2);
  except
    on E: Exception do begin
      FreeAndNil(cfp);
      FreeAndNil(uncfp);
      WriteLn(ErrOutput, 'Error: ', E.Message);
      Halt(1);
    end;
  end;
end.