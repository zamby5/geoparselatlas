/* imar-3d.js — İmar / Bina Oturumu (Faz 1). dp-3d.js'ten SONRA yüklenir; dp-3d.js motorunu yeniden kullanır.
   Hesap motoru (IMAR.hesapla) saf fonksiyondur, tarayıcısız çalışır (Node testi: imar-test.js).
   Örnek yapılaşma simülasyonudur; resmî imar durumu belgesi esastır. */
(function(root){
'use strict';
var R=6371008.8,K=Math.PI/180,IBARE='Örnek yapılaşma simülasyonudur. Bağlayıcı değildir; resmî imar durumu belgesi esastır.';
var IMAR={IBARE:IBARE};

/* ── Geometri yardımcıları ── */
function shoe(P){var a=0,i,j;for(i=0,j=P.length-1;i<P.length;j=i++)a+=(P[j][0]*P[i][1]-P[i][0]*P[j][1]);return a/2;}
function pip(P,x,y){var c=false,i,j,a,b;for(i=0,j=P.length-1;i<P.length;j=i++){a=P[i];b=P[j];
  if((a[1]>y)!==(b[1]>y)&&x<(b[0]-a[0])*(y-a[1])/(b[1]-a[1])+a[0])c=!c;}return c;}
function orient(a,b,c){return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);}
function cross(a,b,c,d){var o1=orient(a,b,c),o2=orient(a,b,d),o3=orient(c,d,a),o4=orient(c,d,b);return o1*o2<0&&o3*o4<0;}
function clip(P,a,n,off){var out=[],i,A,B,da,db,t;
  for(i=0;i<P.length;i++){A=P[i];B=P[(i+1)%P.length];
    da=(A[0]-a[0])*n[0]+(A[1]-a[1])*n[1]-off;db=(B[0]-a[0])*n[0]+(B[1]-a[1])*n[1]-off;
    if(da>=0)out.push(A);
    if((da>=0)!==(db>=0)){t=da/(da-db);out.push([A[0]+t*(B[0]-A[0]),A[1]+t*(B[1]-A[1])]);}}
  return out;}
function fits(P,x0,y0,x1,y1){var e=1e-6,i,j,c,v,s;x0+=e;y0+=e;x1-=e;y1-=e;
  c=[[x0,y0],[x1,y0],[x1,y1],[x0,y1]];
  for(i=0;i<4;i++)if(!pip(P,c[i][0],c[i][1]))return false;
  for(i=0;i<P.length;i++){v=P[i];if(v[0]>x0&&v[0]<x1&&v[1]>y0&&v[1]<y1)return false;}
  for(i=0;i<P.length;i++){s=P[(i+1)%P.length];for(j=0;j<4;j++)if(cross(P[i],s,c[j],c[(j+1)%4]))return false;}
  return true;}

/* centroid referanslı eşdikdörtgensel izdüşüm (boylamda cos(lat)) */
IMAR.project=function(ring){var pts=ring.slice(),i,lat0=0,lng0=0;
  if(pts.length>1&&pts[0][0]===pts[pts.length-1][0]&&pts[0][1]===pts[pts.length-1][1])pts.pop();
  for(i=0;i<pts.length;i++){lng0+=pts[i][0];lat0+=pts[i][1];}lng0/=pts.length;lat0/=pts.length;
  var kx=R*K*Math.cos(lat0*K),ky=R*K,xy=pts.map(function(p){return [(p[0]-lng0)*kx,(p[1]-lat0)*ky];});
  if(shoe(xy)<0)xy.reverse();   // saat yönünün tersi (CCW): iç normal = kenarın solu
  return {xy:xy,lng0:lng0,lat0:lat0,kx:kx,ky:ky};};
IMAR.unproject=function(ref,p){return [ref.lng0+p[0]/ref.kx,ref.lat0+p[1]/ref.ky];};
IMAR.kenarlar=function(xy){var out=[],i,a,b,dx,dy,l;
  for(i=0;i<xy.length;i++){a=xy[i];b=xy[(i+1)%xy.length];dx=b[0]-a[0];dy=b[1]-a[1];l=Math.sqrt(dx*dx+dy*dy)||1e-9;
    out.push({i:i,a:a,b:b,len:l,d:[dx/l,dy/l],n:[-dy/l,dx/l],mid:[(a[0]+b[0])/2,(a[1]+b[1])/2]});}
  return out;};
/* yol kenarına göre rol: on / arka / sag / sol */
IMAR.roller=function(E,r){var ro=E[r],right=[ro.n[1],-ro.n[0]],out=[],i,dn,s;
  for(i=0;i<E.length;i++){if(i===r){out.push('on');continue;}
    dn=E[i].n[0]*ro.n[0]+E[i].n[1]*ro.n[1];
    if(dn<-0.7){out.push('arka');continue;}
    s=(E[i].mid[0]-ro.mid[0])*right[0]+(E[i].mid[1]-ro.mid[1])*right[1];
    out.push(s>=0?'sag':'sol');}
  return out;};
var ROL={on:'Ön',sag:'Sağ yan',sol:'Sol yan',arka:'Arka'};IMAR.ROL=ROL;
function f(v,d){return (Math.round(v*Math.pow(10,d==null?1:d))/Math.pow(10,d==null?1:d)).toString().replace('.',',');}

/* Ana hesap. v: {taks,kaks,hmax,katAdedi,katYuksekligi,cekme:{on,sag,sol,arka},yolKenar}; alan boşsa null */
IMAR.hesapla=function(ring,v){
  var res={ok:false,uyarilar:[],adimlar:[]},U=res.uyarilar,S=res.adimlar,pr=IMAR.project(ring),xy=pr.xy,E=IMAR.kenarlar(xy),
    A=shoe(xy),r=v.yolKenar|0,c=v.cekme||{},i,k;
  res.ref=pr;res.xy=xy;res.parselAlan=A;
  if(r<0||r>=E.length){U.push('Yola cephe kenarı seçilmedi.');return res;}
  if(v.taks!=null&&(v.taks<=0||v.taks>1)){U.push('TAKS 0 ile 1 arasında olmalı.');return res;}
  if(v.kaks!=null&&v.kaks<=0){U.push('KAKS pozitif olmalı.');return res;}
  if(v.taks==null&&v.kaks==null){U.push('TAKS veya KAKS gerekli.');return res;}
  if(v.hmax==null&&v.katAdedi==null){U.push('Hmax veya kat adedi gerekli.');return res;}
  var keys=['on','sag','sol','arka'];
  for(k=0;k<4;k++){if(c[keys[k]]==null){U.push('Çekme eksik: '+ROL[keys[k]]+'.');return res;}if(c[keys[k]]<0){U.push('Çekmeler negatif olamaz.');return res;}}
  var roller=IMAR.roller(E,r);res.roller=roller;res.kenarlar=E;res.road=E[r];
  S.push('Parsel alanı = '+f(A)+' m²');
  var P=xy.slice();
  for(i=0;i<E.length&&P.length>=3;i++)P=clip(P,E[i].a,E[i].n,c[roller[i]]);
  var B=P.length>=3?Math.abs(shoe(P)):0;
  if(B<1e-3){U.push('Çekmelerden sonra yapılaşma alanı kalmıyor.');res.cekmeAlan=0;return res;}
  res.cekmePoly=P;res.cekmeAlan=B;S.push('Çekme sonrası yapılaşma alanı = '+f(B)+' m²');
  var tabanMax=v.taks!=null?v.taks*A:v.kaks*A;
  if(v.taks!=null)S.push('Taban ≤ TAKS × parsel = '+f(v.taks,2)+' × '+f(A)+' = '+f(tabanMax)+' m²');
  else{S.push('TAKS yok: taban ≤ KAKS × parsel = '+f(tabanMax)+' m² (üst sınır)');U.push('TAKS girilmedi; taban alanı yalnızca yapılaşma alanı ve KAKS ile sınırlı.');}
  var hedef=Math.min(tabanMax,B);
  if(tabanMax>B)U.push('TAKS taban alanı ('+f(tabanMax)+' m²) çekme sonrası alandan büyük; taban çekmelerle sınırlı.');
  /* yola paralel en büyük dikdörtgen: yol çerçevesinde (u=yol yönü, w=içeri) */
  var ro=E[r],L=P.map(function(p){var dx=p[0]-ro.a[0],dy=p[1]-ro.a[1];return [dx*ro.d[0]+dy*ro.d[1],dx*ro.n[0]+dy*ro.n[1]];}),
    mnx=1e9,mny=1e9,mxx=-1e9,mxy=-1e9;
  L.forEach(function(p){mnx=Math.min(mnx,p[0]);mxx=Math.max(mxx,p[0]);mny=Math.min(mny,p[1]);mxy=Math.max(mxy,p[1]);});
  var bw=mxx-mnx,bd=mxy-mny,ratios=[bw/bd,1,1.25,1.5,2,2.5,3,.8,.67,.5,.4],N=14,best=null,fr,ri,ix,iy,w,d,x,y,ar;
  for(fr=1;fr>=0.08&&!best;fr-=0.04){ar=hedef*fr;
    for(ri=0;ri<ratios.length&&!best;ri++){w=Math.sqrt(ar*ratios[ri]);d=ar/w;if(w>bw+1e-6||d>bd+1e-6)continue;
      for(ix=0;ix<=N&&!best;ix++)for(iy=0;iy<=N&&!best;iy++){x=mnx+(bw-w)*ix/N;y=mny+(bd-d)*iy/N;
        if(fits(L,x,y,x+w,y+d))best={x:x,y:y,w:w,d:d};}}}
  if(!best){U.push('Yapılaşma alanına dikdörtgen taban yerleştirilemedi.');return res;}
  var tl=[[best.x,best.y],[best.x+best.w,best.y],[best.x+best.w,best.y+best.d],[best.x,best.y+best.d]];
  res.rect=tl.map(function(q){return [ro.a[0]+q[0]*ro.d[0]+q[1]*ro.n[0],ro.a[1]+q[0]*ro.d[1]+q[1]*ro.n[1]];});
  res.taban=best.w*best.d;res.tabanW=best.w;res.tabanD=best.d;
  if(res.taban<hedef*0.9)U.push('Dikdörtgen yaklaşımı: taban alanı üst sınırın %'+Math.round(res.taban/hedef*100)+'\'sında (parsel biçimi nedeniyle).');
  S.push('Yerleşen taban = '+f(best.w)+' × '+f(best.d)+' = '+f(res.taban)+' m²');
  /* kat sayısı */
  var kh=v.katYuksekligi||3,nH=v.hmax!=null?Math.floor(v.hmax/kh+1e-9):null,
    nK=v.kaks!=null?Math.floor(v.kaks*A/res.taban+1e-9):null,cands=[];
  if(v.katAdedi!=null)cands.push(v.katAdedi);if(nH!=null)cands.push(nH);if(nK!=null)cands.push(nK);
  var n=Math.min.apply(null,cands);
  if(v.hmax!=null)S.push('Kat (Hmax) = ⌊'+f(v.hmax)+' / '+f(kh)+'⌋ = '+nH);
  if(v.kaks!=null)S.push('Kat (emsal) = ⌊KAKS × parsel / taban⌋ = ⌊'+f(v.kaks,2)+' × '+f(A)+' / '+f(res.taban)+'⌋ = '+nK);
  if(v.katAdedi!=null)S.push('Belgedeki kat adedi = '+v.katAdedi);
  if(n<1){U.push('Kurallar bu tabanda en az 1 kata izin vermiyor.');n=0;}
  res.katSayisi=n;res.katYuk=kh;res.yukseklik=n*kh;res.toplam=n*res.taban;
  S.push('Seçilen kat = '+n+' → yükseklik '+f(res.yukseklik)+' m; toplam inşaat = '+f(res.toplam)+' m²');
  if(v.kaks!=null&&res.toplam>v.kaks*A+1e-6)U.push('Toplam inşaat alanı KAKS sınırını aşıyor.');
  if(v.hmax!=null&&res.yukseklik>v.hmax+1e-6)U.push('Bina yüksekliği Hmax\'ı aşıyor.');
  res.ok=n>=1;return res;};

/* ── Kot: en küçük kareler düzlemi z=a·x+b·y+c (≥3 doğrusal olmayan nokta) ── */
IMAR.duzlem=function(P){var n=P.length,i,xm=0,ym=0,zm=0,sxx=0,sxy=0,syy=0,sxz=0,syz=0,det,a,b;
  if(n<3)return null;
  for(i=0;i<n;i++){xm+=P[i].x;ym+=P[i].y;zm+=P[i].z;}xm/=n;ym/=n;zm/=n;
  for(i=0;i<n;i++){var dx=P[i].x-xm,dy=P[i].y-ym,dz=P[i].z-zm;sxx+=dx*dx;sxy+=dx*dy;syy+=dy*dy;sxz+=dx*dz;syz+=dy*dz;}
  det=sxx*syy-sxy*sxy;if(!(det>1e-9*(sxx+syy)*(sxx+syy)))return null;   // doğrusal: düzlem yok
  a=(sxz*syy-syz*sxy)/det;b=(syz*sxx-sxz*sxy)/det;
  return {a:a,b:b,c:zm-a*xm-b*ym,egim:Math.sqrt(a*a+b*b)*100};};
/* Kot modeli. k:{yol,arka,sifir,pts:[{n,z}],hmax,baz}; n: gösterilen kat. Belge kotu yoksa null döner (DEM'e düşülmez). */
IMAR.kotHesap=function(res,k,n){
  if(!res||!res.ok||!k)return null;
  var has=k.yol!=null||k.arka!=null||k.sifir!=null||(k.pts&&k.pts.length);if(!has)return null;
  var ro=res.road,xy=res.xy,pts=[],o={mod:'duz',egim:0,uyari:[]},zf=null,grad=null,i,depth=0,W=function(p){return (p[0]-ro.a[0])*ro.n[0]+(p[1]-ro.a[1])*ro.n[1];};
  (k.pts||[]).forEach(function(q){var v=xy[q.n-1];if(v&&isFinite(q.z))pts.push({x:v[0],y:v[1],z:q.z,n:q.n});});
  xy.forEach(function(p){depth=Math.max(depth,W(p));});
  if(pts.length>=3){var pl=IMAR.duzlem(pts);if(pl){o.mod='duzlem';o.egim=pl.egim;grad=[pl.a/Math.sqrt(pl.a*pl.a+pl.b*pl.b),pl.b/Math.sqrt(pl.a*pl.a+pl.b*pl.b)];zf=function(x,y){return pl.a*x+pl.b*y+pl.c;};}
    else o.uyari.push('Kot noktaları doğrusal; düzlem uydurulamadı.');}
  if(!zf&&k.yol!=null&&k.arka!=null&&depth>0){var s=(k.arka-k.yol)/depth;o.mod='iki-nokta';o.egim=Math.abs(s)*100;grad=s>=0?[ro.n[0],ro.n[1]]:[-ro.n[0],-ro.n[1]];zf=function(x,y){return k.yol+s*W([x,y]);};}
  if(!zf){var zc=k.yol!=null?k.yol:(k.sifir!=null?k.sifir:0);zf=function(){return zc;};}
  var zs=xy.map(function(p){return zf(p[0],p[1]);});o.zf=zf;o.grad=grad;o.zmin=Math.min.apply(null,zs);o.zmax=Math.max.apply(null,zs);o.dH=o.zmax-o.zmin;
  var mid=[(ro.a[0]+ro.b[0])/2,(ro.a[1]+ro.b[1])/2];
  o.base=k.sifir!=null?k.sifir:(k.yol!=null?k.yol:zf(mid[0],mid[1]));o.baseKaynak=k.sifir!=null?'sıfır kotu':(k.yol!=null?'yol kotu':'türetildi');
  var cx=0,cy=0;res.rect.forEach(function(p){cx+=p[0]/4;cy+=p[1]/4;});
  var wc=W([cx,cy]),ws=res.rect.map(W),prof=[],N=12;
  for(i=0;i<=N;i++){var w=depth*i/N,px=cx+(w-wc)*ro.n[0],py=cy+(w-wc)*ro.n[1];prof.push([w,zf(px,py)]);}
  var kh=res.katYuk,hz=null;if(k.hmax!=null){if(k.baz==='zemin')hz=o.base+k.hmax;else if(k.baz==='yol')hz=(k.yol!=null?k.yol:prof[0][1])+k.hmax;}
  o.kesit={prof:prof,w0:Math.min.apply(null,ws),w1:Math.max.apply(null,ws),base:o.base,n:n,kh:kh,hmax:k.hmax,hmaxZ:hz,baz:k.baz||'',yol:k.yol};
  return o;};

/* Kot dilimli zemin: parseli eğim yönüne dik şeritlere böler; her şeridin yüksekliği (zf − min kot). Şematiktir. */
IMAR.zemin=function(res,kt){if(!res||!kt||!kt.grad||!(kt.dH>=0.05))return [];
  var xy=res.xy,g=kt.grad,zref=Math.min(kt.zmin,kt.base),ts=xy.map(function(p){return p[0]*g[0]+p[1]*g[1];}),t0=Math.min.apply(null,ts),t1=Math.max.apply(null,ts),
    N=Math.max(6,Math.min(40,Math.ceil((t1-t0)/0.5))),dt=(t1-t0)/N,out=[],i,lo,hi,P,cx,cy;
  for(i=0;i<N;i++){lo=t0+i*dt;hi=lo+dt;P=clip(clip(xy.slice(),[0,0],g,lo),[0,0],[-g[0],-g[1]],-hi);if(P.length<3)continue;
    cx=0;cy=0;P.forEach(function(q){cx+=q[0]/P.length;cy+=q[1]/P.length;});out.push({xy:P,h:Math.max(.05,kt.zf(cx,cy)-zref)});}
  return out;};
/* ── Plan notu / belge metninden aday çıkarımı (her aday kaynak metinde geçer; onay gerekir) ── */
function pn(s){var n=parseFloat(String(s).replace(',','.'));return isFinite(n)?n:null;}
var NW={'BİR':1,'İKİ':2,'ÜÇ':3,'DÖRT':4,'BEŞ':5,'ALTI':6,'YEDİ':7,'SEKİZ':8,'DOKUZ':9,'ON':10};
function nw(w){var v=NW[String(w).toLocaleUpperCase('tr')];return v==null?null:v;}
IMAR.cikar=function(text){var T=String(text||''),out=[],seen={},D=[
  ['TAKS','taks',/\bT\.?A\.?K\.?S\.?\s*(?:oranı|değeri)?\s*[:=]?\s*([01]?[.,]\d+|1)\b/gi,''],
  ['KAKS','kaks',/\b(?:K\.?A\.?K\.?S\.?|Emsal)\s*(?:oranı|değeri)?\s*[:=]?\s*(\d+(?:[.,]\d+)?)/gi,''],
  ['Hmax','hmax',/(?:\bHmax|\bmaxh|\bH\s*max|azami\s+yükseklik|yapı\s+yüksekliği)\s*[:=<≤]*\s*(\d+(?:[.,]\d+)?)\s*(?:m\b|metre)/gi,'m'],
  ['Kat','katAdedi',/\b(\d{1,2})\s*kat(?:lı)?(?![A-Za-z])/gi,''],
  ['Kat adedi','katAdedi',/\bKat\s*Adedi\s*[:=]?\s*([A-Za-zÇĞİIıÖŞÜçğöşü]+|\d{1,2})/gi,''],
  ['Çekme (yol mesafesi → ön)','cekmeOn',/\byol\s*mesafesi\s*[:=]?\s*(\d+(?:[.,]\d+)?)\s*(?:m\b|metre)/gi,'m'],
  ['Çekme (ön)','cekmeOn',/(?:^|[\s,;(])ön\s*(?:bahçe\s*)?çekme(?:\s*mesafesi)?\s*[:=]?\s*(\d+(?:[.,]\d+)?)\s*(?:m\b|metre)/gi,'m'],
  ['Çekme (arka)','cekmeArka',/\barka\s*(?:bahçe\s*)?(?:çekme\s*)?(?:mesafesi\s*)?[:=]?\s*(\d+(?:[.,]\d+)?)\s*(?:m\b|metre)/gi,'m'],
  ['Çekme (yan)','cekmeYan',/\byan\s*(?:bahçe\s*)?(?:çekme\s*)?(?:mesafesi\s*)?[:=]?\s*(\d+(?:[.,]\d+)?)\s*(?:m\b|metre)/gi,'m']];
  D.forEach(function(d){var m,v,key;d[2].lastIndex=0;
    while((m=d[2].exec(T))){v=/^\d/.test(m[1])?pn(m[1]):nw(m[1]);if(v==null||(d[1]==='taks'&&(v<=0||v>1)))continue;key=d[1]+'|'+v;if(seen[key])continue;seen[key]=1;
      out.push({konu:d[0],alan:d[1],deger:v,birim:d[3],kaynakMetin:m[0].trim()});}});
  return out;};
/* Aday doğrulama: sayı (rakam ya da sayı sözcüğü) kaynakMetin içinde geçmeli; metin kaynağıysa kaynakMetin de kaynak metinde geçmeli. */
IMAR.dogrula=function(a,src){var raw=String(a&&a.kaynakMetin||''),k=raw.replace(/,/g,'.'),ok=false,m=k.match(/\d+(?:\.\d+)?/g)||[];
  if(!a||typeof a.deger!=='number'||!isFinite(a.deger))return false;
  m.forEach(function(x){if(Math.abs(parseFloat(x)-a.deger)<1e-9)ok=true;});
  if(!ok)raw.split(/[^A-Za-zÇĞİIıÖŞÜçğöşü]+/).forEach(function(w){if(w&&nw(w)===a.deger)ok=true;});
  if(ok&&src!=null){var nz=function(t){return String(t).replace(/\s+/g,' ').trim().toLocaleLowerCase('tr');};ok=nz(src).indexOf(nz(a.kaynakMetin))>-1;}
  return ok;};

IMAR.ringOf=function(g){var best=null,ba=-1,t=0;
  if(!g)return null;
  if(g.type==='Polygon')return {ring:g.coordinates[0],multi:false,delik:g.coordinates.length>1};
  if(g.type==='MultiPolygon'){g.coordinates.forEach(function(pl){var a=Math.abs(shoe(pl[0]));if(a>ba){ba=a;best=pl[0];}t++;});
    return {ring:best,multi:t>1,delik:false};}
  return null;};

if(typeof module!=='undefined'&&module.exports){module.exports=IMAR;}
root.IMAR=IMAR;
if(typeof document==='undefined'||typeof window==='undefined')return;

/* ═════════════ Tarayıcı bölümü: panel, katmanlar, yakalama ═════════════ */
var S=null,mp=null;
function $(i){return document.getElementById(i);}
function esc(s){return String(s==null?'':s).replace(/[&<>"']/g,function(c){return {'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c];});}
function num(v){var n=parseFloat(String(v).replace(',','.'));return isFinite(n)?n:null;}
function ll(P,ref){var o=P.map(function(p){return IMAR.unproject(ref,p);});o.push(o[0]);return o;}

var CSS='#imarP{position:absolute;left:8px;bottom:8px;z-index:3;width:min(360px,calc(100vw - 16px));max-height:62vh;overflow:auto;background:rgba(13,34,71,.94);color:#fff;border:1px solid #b8932a;border-radius:12px;padding:10px;font:600 12px Nunito,system-ui,sans-serif}'+
'#imarP h3{margin:0 0 6px;font-size:13px;color:#b8932a}#imarP .g{display:grid;grid-template-columns:1fr 1fr;gap:6px}#imarP label{display:block;font-size:10px;color:#cbd5e1}'+
'#imarP input,#imarP select,#imarP textarea{width:100%;box-sizing:border-box;padding:5px;border-radius:6px;border:1px solid #475569;background:#0b1730;color:#fff;font:600 12px Nunito,system-ui,sans-serif}'+
'#imarP .b{border:0;border-radius:14px;padding:7px 11px;background:#b8932a;color:#0d2247;font:800 11px Nunito,sans-serif;margin:6px 4px 0 0}#imarP .b[disabled]{opacity:.4}'+
'#imarP .w{color:#FBBF24;font-size:11px;margin-top:4px}#imarP .s{font-size:11px;color:#e2e8f0;margin-top:6px;line-height:1.5}#imarP .ib{margin-top:8px;font-size:10px;color:#FBBF24}'+
'#imarP .th{display:flex;flex-wrap:wrap;gap:4px;margin-top:6px}#imarP .th img{width:84px;border-radius:4px;border:1px solid #475569}.imarR{display:inline-block;padding:1px 6px;border-radius:8px;background:#92400e;font-size:10px}';

function panel(){
  var d=document.createElement('div');d.id='imarP';
  d.innerHTML='<style>'+CSS+'</style><h3>🏗 İmar / Bina Oturumu</h3>'+
  '<div class="g"><label>Belge türü<select id="iBt"><option>İmar durumu</option><option>İmar çapı</option></select></label>'+
  '<label>Belge tarihi<input id="iBd" type="date"></label>'+
  '<label>Belediye<input id="iBe" maxlength="60"></label><label>Belge no<input id="iBn" maxlength="30"></label>'+
  '<label>Plan fonksiyonu<input id="iPf" maxlength="60"></label><label>Yapılaşma nizamı<input id="iNz" maxlength="40"></label></div>'+
  '<div class="g" style="margin-top:6px"><label>TAKS<input id="iTaks" inputmode="decimal" placeholder="0,30"></label><label>KAKS (Emsal)<input id="iKaks" inputmode="decimal" placeholder="1,20"></label>'+
  '<label>Hmax (m)<input id="iHmax" inputmode="decimal"></label><label>Kat adedi<input id="iKat" inputmode="numeric"></label>'+
  '<label>Kat yüksekliği (m) <span id="iKyB"></span><input id="iKy" inputmode="decimal" placeholder="boşsa 3 (varsayım)"></label>'+
  '<label>Yola cephe kenarı<select id="iYol"></select></label>'+
  '<label>Ön çekme (m)<input id="iCo" inputmode="decimal"></label><label>Arka çekme (m)<input id="iCa" inputmode="decimal"></label>'+
  '<label>Sağ yan çekme (m)<input id="iCs" inputmode="decimal"></label><label>Sol yan çekme (m)<input id="iCl" inputmode="decimal"></label>'+
  '<label>Değer kaynağı<select id="iSrc"><option value="belge">Belge ✅</option><option value="kullanici">Elle ✎</option></select></label></div>'+
  '<details style="margin-top:6px"><summary>📄 Belge / plan notu oku</summary>'+
  '<label>A · Çap / imar durumu metni<textarea id="iTA" rows="3" maxlength="4000"></textarea></label><input type="file" id="iFA" accept=".pdf,image/*"> <button class="b" id="iXA">Sayıları çıkar</button><button class="b" id="iGA">Groq ile oku</button>'+
  '<label>B · Plan notları<textarea id="iTB" rows="3" maxlength="4000"></textarea></label><input type="file" id="iFB" accept=".pdf,image/*"> <button class="b" id="iXB">Sayıları çıkar</button><button class="b" id="iGB">Groq ile oku</button>'+
  '<div class="s" id="iCand"></div></details>'+
  '<details style="margin-top:6px"><summary>⛰ Kotlar (yalnızca belgeden)</summary><div class="g">'+
  '<label>Yol kotu (m)<input id="iYk" inputmode="decimal"></label><label>Arka kot (m)<input id="iAk" inputmode="decimal"></label>'+
  '<label>±0,00 kotu (m)<input id="iSk" inputmode="decimal"></label><label>Hmax neye göre?<select id="iHb"><option value="">seçin</option><option value="yol">yol kotu</option><option value="zemin">zemin (±0,00)</option><option value="plannotu">plan notu</option></select></label></div>'+
  '<label>Köşe kotları (satır: köşe-no kot; köşe N = Kenar N başlangıcı)<textarea id="iKk" rows="2" placeholder="1 100,2"></textarea></label></details>'+
  '<details style="margin-top:6px"><summary>🎬 Video / çevre</summary><div class="g"><label>Format<select id="iVf"><option value="9:16">9:16 dikey</option><option value="16:9">16:9 yatay</option></select></label>'+
  '<label>İletişim satırı<input id="iVc" maxlength="80"></label></div><div class="s" id="iPoiI"></div><button class="b" id="iVid">🎬 Video kaydet (≈46 sn)</button></details>'+
  '<label style="margin-top:6px;display:flex;gap:6px;align-items:center"><input id="iOk" type="checkbox" style="width:auto"> Değerleri belgeden kontrol ettim, onaylıyorum</label>'+
  '<button class="b" id="iGo">Hesapla ve çiz</button><button class="b" id="iDon">⟳ Orbit</button>'+
  '<label id="iKatL" style="display:none">Kat sayısı: <b id="iKatV"></b><input id="iKatS" type="range" min="1" max="1" value="1"></label>'+
  '<button class="b" id="iCap" disabled>📷 Kare yakala</button><button class="b" id="iAll" disabled>📷 Tümünü yakala (6 + 8)</button>'+
  '<div class="w" id="iWarn"></div><div class="s" id="iSum"></div><div class="th" id="iTh"></div><div class="ib">'+esc(IBARE)+'</div>';
  return d;}

function readVals(){var g=function(i){return num($(i).value);};
  var kat=g('iKat'),ky=g('iKy');
  return {taks:g('iTaks'),kaks:g('iKaks'),hmax:g('iHmax'),katAdedi:kat!=null?Math.round(kat):null,katYuksekligi:ky,
    cekme:{on:g('iCo'),arka:g('iCa'),sag:g('iCs'),sol:g('iCl')},yolKenar:+$('iYol').value};}


function setSrc(name,fc){var s=mp.getSource(name);if(s)s.setData(fc);}
function emp(){return {type:'FeatureCollection',features:[]};}
function poly(ring,props){return {type:'Feature',properties:props||{},geometry:{type:'Polygon',coordinates:[ring]}};}

function drawBuilding(n){
  var res=S.res,fs=[],i,kh=res.katYuk,rl=ll(res.rect,res.ref),z0=S.zoff||0;
  for(i=0;i<n;i++)fs.push(poly(rl,{b:z0+i*kh,h:z0+(i+1)*kh-0.12,c:i%2?'#e2e8f0':'#f8fafc'}));
  setSrc('imarBina',{type:'FeatureCollection',features:fs});
  S.kat=n;$('iKatV').textContent=n+' · '+(n*kh).toFixed(1).replace('.',',')+' m';
  $('iSum').dataset.kat=n;sumTxt();}

function sumTxt(){var res=S.res,n=S.kat||res.katSayisi,v=S.vals,h='';
  res.adimlar.forEach(function(a){h+=esc(a)+'<br>';});
  h+='<b>Gösterilen:</b> '+n+' kat · toplam '+(n*res.taban).toFixed(1).replace('.',',')+' m²';
  h+=' <span class="imarR" style="background:#065f46">değerler: '+($('iSrc').value==='belge'?'belge ✅':'elle ✎')+'</span>';
  if(v.katYuksekligi==null)h+=' <span class="imarR">kat yüksekliği: VARSAYIM 3 m</span>';
  if(S.kotTxt)h+='<br>'+esc(S.kotTxt);
  $('iSum').innerHTML=h;}

function drawEdges(){var res=S.res0,E=res.kenarlar,r=+$('iYol').value;
  setSrc('imarYol',{type:'Feature',properties:{},geometry:{type:'LineString',coordinates:[IMAR.unproject(res.ref,E[r].a),IMAR.unproject(res.ref,E[r].b)]}});}

function go(){
  var v=readVals(),W=$('iWarn');S.vals=v;S.kinp=readKot();
  if(v.hmax!=null&&!$('iHb').value){W.textContent='Hmax neye göre ölçülüyor? "Kotlar" bölümünden seçin (belgede yoksa varsayılmaz).';lock(true);return;}
  var res=IMAR.hesapla(S.ring,v);S.res=res;S.kt=null;S.zoff=0;setSrc('imarZemin',emp());
  var w=res.uyarilar.slice();
  if(S.multi)w.push('Parsel birden çok parçalı: yalnızca en büyük parçaya yerleştirildi.');
  if(S.delik)w.push('Parselde delik var: yerleşimde dikkate alınmadı.');
  if(!S.kinp.var){if(S.topo&&S.topo.slope>10)w.push('Arazi eğimi oturumu etkiler (kazı/dolgu); kot farkı hesaplanmadı, zemin düz çizildi.');
    w.push('Kot belgede yok; DEM kaba çözünürlüklü, kot kullanılmadı.');}
  W.innerHTML=w.map(esc).join('<br>');
  if(!res.cekmePoly){setSrc('imarYap',emp());setSrc('imarBina',emp());$('iSum').innerHTML=res.adimlar.map(esc).join('<br>');lock(true);return;}
  setSrc('imarBand',poly(ll(res.xy,res.ref)));
  setSrc('imarYap',poly(ll(res.cekmePoly,res.ref)));
  drawEdges();
  if(!res.ok){setSrc('imarBina',emp());$('iSum').innerHTML=res.adimlar.map(esc).join('<br>');lock(true);return;}
  S.kt=S.kinp.var?IMAR.kotHesap(res,S.kinp,res.katSayisi):null;
  if(S.kt&&S.kt.dH>=0.05){S.zoff=S.kt.base-Math.min(S.kt.zmin,S.kt.base);setSrc('imarZemin',{type:'FeatureCollection',features:IMAR.zemin(res,S.kt).map(function(z){return poly(ll(z.xy,res.ref),{h:z.h});})});}
  var sl=$('iKatS');sl.max=res.katSayisi;sl.min=1;sl.value=res.katSayisi;$('iKatL').style.display='block';
  drawBuilding(res.katSayisi);kotWarn();lock(false);}

function lock(dis){var ok=$('iOk').checked&&!S.bekleyen;$('iCap').disabled=$('iAll').disabled=dis||!ok;
  if(!dis&&!ok)$('iWarn').innerHTML+='<br>Yakalama için değerleri onaylayın.';}

/* ── Yakalama ── */
function idle(){return new Promise(function(ok){var done=false,t=setTimeout(function(){if(!done){done=true;ok(false);}},9000);
  mp.once('idle',function(){if(!done){done=true;clearTimeout(t);ok(true);}});mp.triggerRepaint();});}
function pill(c,t,x,y,s){c.font='800 '+Math.round(15*s)+'px Nunito,system-ui,sans-serif';var w=c.measureText(t).width+14*s,h=24*s;
  c.fillStyle='rgba(13,34,71,.88)';c.fillRect(x-w/2,y-h/2,w,h);c.fillStyle='#fff';c.textAlign='center';c.textBaseline='middle';c.fillText(t,x,y);}
function fa(a){return Math.max(0,Math.min(1,a));}
function dtx(q){return (q.mesafeM>=1000?fm1(q.mesafeM/1000)+' km':q.mesafeM+' m')+(q.sureDk!=null?' · '+q.sureDk+' dk':'');}
function fm1(v){return (Math.round(v*10)/10).toString().replace('.',',');}
function card(c,s,x0,y0,w,lines,al){var h=(lines.length*28+16)*s;c.save();c.globalAlpha=al;c.fillStyle='rgba(13,34,71,.93)';c.fillRect(x0,y0,w,h);c.strokeStyle='#b8932a';c.lineWidth=2*s;c.strokeRect(x0,y0,w,h);
  c.textAlign='left';c.textBaseline='middle';lines.forEach(function(l,i){c.font=(l[1]?'800 ':'600 ')+Math.round((l[1]?19:16)*s)+'px Nunito,system-ui,sans-serif';c.fillStyle=l[2]||'#fff';c.fillText(l[0],x0+16*s,y0+(26+i*28)*s,w-32*s);});c.restore();}
/* Sahne katmanları (video ve çevre görseli): v={k:sahne,u:0..1} */
function ov(c,W,H,s,v,P){var k=v.k,u=v.u,res=S.res,x=S.vals,bh=66*s,n=S.kat||res.katSayisi,cw=Math.min(W-40*s,520*s),cx0=(W-cw)/2;
  if(k==='parsel'){var L=[];if(S.ada||S.parsel)L.push(['Ada '+(S.ada||'—')+' / Parsel '+(S.parsel||'—'),1,'#b8932a']);L.push(['Alan: '+fm1(res.parselAlan)+' m²']);card(c,s,20*s,90*s,cw,L,fa(u*5)*fa((1-u)*8));}
  if(k==='cap'){var b=[$('iBt').value,$('iBe').value,$('iBd').value,$('iBn').value,$('iPf').value,$('iNz').value],nm=['Belge','Belediye','Tarih','No','Plan fonksiyonu','Nizam'],L2=[['İMAR BELGESİ',1,'#b8932a']];
    b.forEach(function(q,i){if(q)L2.push([nm[i]+': '+q]);});card(c,s,cx0,(H-bh)/2-100*s,cw,L2,fa(u*5)*fa((1-u)*6));}
  if(k==='bina'||k==='d360'){var kk=k==='bina'?Math.max(1,Math.ceil(n*u)):n;pill(c,kk+' kat',W/2,80*s,s*1.2);}
  if(k==='ozet'){var L3=[['ÖZET',1,'#b8932a'],['TAKS '+(x.taks!=null?String(x.taks).replace('.',','):'—')+' · KAKS '+(x.kaks!=null?x.kaks:'—')+' · Hmax '+(x.hmax!=null?x.hmax+' m':'—')],
      [n+' kat · taban '+fm1(res.taban)+' m²'],['Toplam inşaat '+fm1(n*res.taban)+' m²']],q=S.alint&&S.alint[0];
    if(x.katYuksekligi==null)L3.push(['VARSAYIM: kat yüksekliği 3 m','','#FBBF24']);if(q)L3.push(['“'+q.slice(0,90)+(q.length>90?'…':'')+'”','','#cbd5e1']);
    card(c,s,cx0,(H-bh)/2-120*s,cw,L3,fa(u*5)*fa((1-u)*6));}
  if(k==='cta'){c.save();c.globalAlpha=fa(u*3)*.92;c.fillStyle='#0d2247';c.fillRect(0,0,W,H-bh);c.globalAlpha=fa(u*3);c.fillStyle='#b8932a';c.textAlign='center';c.textBaseline='middle';
    c.font='800 '+Math.round(46*s)+'px Nunito,sans-serif';c.fillText('TURYAP QUEEN',W/2,(H-bh)/2-20*s);c.fillStyle='#fff';c.font='700 '+Math.round(20*s)+'px Nunito,sans-serif';c.fillText($('iVc').value||'',W/2,(H-bh)/2+30*s,W-40*s);c.restore();}
  if(k==='poi'&&hasEnv()){var pr=res.ref,pois=S.pois||[],iso=S.iso||[],maxd=Math.max.apply(null,pois.map(function(q){return q.mesafeM;}).concat([200])),rr=[250,500,1000,2000,5000].filter(function(r){return r<=maxd*1.4;});if(!rr.length)rr=[250];
    if(iso.length){var COL=[['rgba(239,68,68,.22)','#ef4444'],['rgba(245,158,11,.20)','#f59e0b'],['rgba(34,197,94,.18)','#22c55e'],['rgba(59,130,246,.16)','#3b82f6']],nI=iso.length;
      iso.forEach(function(q,idx){var rank=nI-1-idx,cl=COL[Math.min(rank,3)],al=fa((u*2.2-rank*.4)/.5),best=null,bd=-1e18;if(al<=0)return;c.save();c.globalAlpha=al;
        q.rings.forEach(function(r){c.beginPath();r.forEach(function(g,j){var t=P(g);j?c.lineTo(t[0],t[1]):c.moveTo(t[0],t[1]);if(j%4===0){var d=t[0]*.55-t[1]*.83;if(d>bd){bd=d;best=t;}}});c.closePath();c.fillStyle=cl[0];c.fill();c.lineWidth=2.5*s;c.strokeStyle=cl[1];c.stroke();});
        if(best)pill(c,q.min+' dk',best[0],best[1],s*.85);c.restore();});}
    else rr.forEach(function(r){c.beginPath();for(var a=0;a<=360;a+=6){var q=P(IMAR.unproject(pr,[r*Math.cos(a*K),r*Math.sin(a*K)]));a?c.lineTo(q[0],q[1]):c.moveTo(q[0],q[1]);}
      c.strokeStyle='rgba(184,147,42,.9)';c.lineWidth=2*s;c.setLineDash([8*s,6*s]);c.stroke();c.setLineDash([]);var t=P(IMAR.unproject(pr,[0,r]));pill(c,r>=1000?(r/1000)+' km':r+' m',t[0],t[1],s*.8);});
    var it=pois.map(function(q,i){var p0=P([q.lng,q.lat]);return {q:q,x:p0[0],y:p0[1],y2:p0[1],a:fa((u*1.8-i*.15)/.3)};}).sort(function(a,b){return a.y-b.y;});
    it.forEach(function(o,i){if(i&&o.y2-it[i-1].y2<34*s)o.y2=it[i-1].y2+34*s;});
    it.forEach(function(o){if(o.a<=0)return;c.save();c.globalAlpha=o.a;c.fillStyle='#b8932a';c.beginPath();c.arc(o.x,o.y,6*s,0,7);c.fill();c.strokeStyle='#b8932a';c.lineWidth=1.5*s;c.beginPath();c.moveTo(o.x,o.y);c.lineTo(o.x,o.y2-14*s);c.stroke();
      pill(c,o.q.ad+' · '+dtx(o.q),o.x,o.y2-26*s,s*.9);c.restore();});
    c.fillStyle='#e2e8f0';c.font='600 '+Math.round(11*s)+'px sans-serif';c.textAlign='left';c.textBaseline='alphabetic';
    c.fillText((iso.length?'Araçla ulaşım alanı (OSM/Valhalla). ':'')+(pois.length?'Mesafeler kuşuçuşudur · Kaynak: '+(pois[0].kaynak||'OSM'):''),12*s,H-bh-10*s);}}
function paint(o,W,H,ad,opt){opt=opt||{};var cv=mp.getCanvas(),c=o.getContext('2d'),cw=mp.getContainer().clientWidth,
  sc=Math.max(W/cv.width,H/cv.height),ox=(W-cv.width*sc)/2,oy=(H-cv.height*sc)/2,k=cv.width/cw*sc,s=Math.min(W,H)/720,res=S.res,v=S.vals,la=opt.labels==null?1:opt.labels,bh=66*s,bd=$('iBd').value;
  if(o.width!==W)o.width=W;if(o.height!==H)o.height=H;c.drawImage(cv,ox,oy,cv.width*sc,cv.height*sc);
  function P(p){var q=mp.project(p);return [q.x*k+ox,q.y*k+oy];}
  if(res&&res.kenarlar&&la>0){c.save();c.globalAlpha=la;
    res.kenarlar.forEach(function(E,i){var ro=res.roller[i],q=P(IMAR.unproject(res.ref,E.mid));if(q[0]>0&&q[0]<W&&q[1]>0&&q[1]<H-bh)pill(c,ROL[ro]+' '+f(v.cekme[ro])+' m',q[0],q[1],s);});
    if(S.kinp&&S.kinp.pts&&S.kinp.pts.length)S.kinp.pts.forEach(function(q){var e=res.kenarlar[q.n-1];if(!e)return;var p0=P(IMAR.unproject(res.ref,e.a));pill(c,'K'+q.n+' '+f(q.z,2)+' m',p0[0],p0[1],s*.8);});
    c.restore();}
  if(res&&res.rect&&opt.bl!==false&&opt.v==null){var cx=0,cy=0;res.rect.forEach(function(p){cx+=p[0]/4;cy+=p[1]/4;});var q=P(IMAR.unproject(res.ref,[cx,cy]));
    pill(c,(S.kat||res.katSayisi)+' kat · '+f((S.kat||res.katSayisi)*res.katYuk)+' m'+(v.hmax!=null?' (Hmax '+f(v.hmax)+' m)':''),q[0],q[1]-40*s,s);}
  if(opt.v)ov(c,W,H,s,opt.v,P);
  var br=mp.getBearing()*K;c.save();c.translate(W-46*s,46*s);c.rotate(-br);c.fillStyle='#b8932a';c.beginPath();c.moveTo(0,-22*s);c.lineTo(9*s,10*s);c.lineTo(0,4*s);c.lineTo(-9*s,10*s);c.closePath();c.fill();c.restore();
  c.fillStyle='#fff';c.font='800 '+Math.round(13*s)+'px Nunito,sans-serif';c.textAlign='center';c.fillText('K',W-46*s,76*s);
  c.fillStyle='rgba(13,34,71,.95)';c.fillRect(0,H-bh,W,bh);c.fillStyle='#b8932a';c.fillRect(0,H-bh,W,2*s);
  c.fillStyle='#fff';c.textAlign='left';c.textBaseline='alphabetic';c.font='800 '+Math.round(15*s)+'px Nunito,sans-serif';
  var bl=[$('iBt').value,$('iBe').value,$('iBn').value,bd].filter(Boolean).join(' · ');c.fillText(ad+(bl?'  |  '+bl:''),14*s,H-bh+24*s,W-28*s);
  c.fillStyle='#FBBF24';c.font='700 '+Math.round(13*s)+'px Nunito,sans-serif';c.fillText(IBARE+(bd?'  ('+bd+')':''),14*s,H-bh+46*s,W-28*s);
  if(v.katYuksekligi==null){c.fillStyle='#92400e';c.fillRect(W-210*s,H-bh+8*s,200*s,20*s);c.fillStyle='#fff';c.font='800 '+Math.round(11*s)+'px Nunito,sans-serif';c.fillText('VARSAYIM: kat yüksekliği 3 m',W-204*s,H-bh+22*s);}
  c.fillStyle='rgba(255,255,255,.75)';c.font='600 '+Math.round(10*s)+'px sans-serif';c.textAlign='right';c.fillText('© Esri · OpenFreeMap/OSM',W-10*s,H-4*s);
  return o;}
function compose(W,H,ad,opt){return paint(document.createElement('canvas'),W,H,ad,opt).toDataURL('image/jpeg',0.85);}

function pause(){var b=$('d3O'),was=!!(b&&b.textContent.indexOf('açık')>-1);if(was)DP3D.toggleOrbit();return was;}
function cam(bearing,pitch){var b=S.bbox,c=mp.cameraForBounds(b,{padding:90,bearing:bearing});
  mp.jumpTo({center:c?c.center:mp.getCenter(),zoom:c?Math.min(c.zoom,19.5):mp.getZoom(),bearing:bearing,pitch:pitch});}
function bear(n){return (Math.atan2(n[0],n[1])/K+360)%360;}
function shot(ad,b,p,W,H){cam(b,p);return idle().then(function(ok){if(!ok)throw new Error('Harita karoları zamanında yüklenemedi (ağ/CORS).');return compose(W,H,ad);});}
function addTh(u,t){var i=document.createElement('img');i.src=u;i.title=t;i.onclick=function(){var a=document.createElement('a');a.href=u;a.download='imar-'+t.replace(/\W+/g,'-')+'.jpg';a.click();};$('iTh').appendChild(i);}

function capOne(){if(!S.res||!S.res.ok)return;var was=pause(),bR=bear(S.res.road.n);
  $('iWarn').textContent='Yakalanıyor…';
  idle().then(function(){var u=compose(1280,720,'Geçerli görünüm');addTh(u,'gorunum');$('iWarn').textContent='✓ Görsel eklendi (indirmek için tıkla)';})
  .catch(function(e){$('iWarn').textContent='⚠ '+e.message;});if(was)setTimeout(DP3D.toggleOrbit,50);}

function hasEnv(){return !!((S.pois&&S.pois.length)||(S.iso&&S.iso.length));}
function isoList(a){var o=[];(Array.isArray(a)?a:[]).forEach(function(q){if(!q||!isFinite(q.min)||!Array.isArray(q.rings))return;
  var r=q.rings.filter(function(x){return Array.isArray(x)&&x.length>2&&x.every(function(c){return Array.isArray(c)&&isFinite(c[0])&&isFinite(c[1]);});});if(r.length)o.push({min:+q.min,rings:r});});
  o.sort(function(a,b){return b.min-a.min;});return o.slice(0,4);}
function camV(b,p,zo,Z0,C0){mp.jumpTo({center:C0,zoom:Z0+zo,bearing:b,pitch:p});}
function base0(rb){var cf=mp.cameraForBounds(S.bbox,{padding:90,bearing:rb});return {Z0:cf?Math.min(cf.zoom,19.5):mp.getZoom(),C0:cf?cf.center:mp.getCenter()};}
function capAll(){if(!S.res||!S.res.ok)return;var was=pause(),rb=bear(S.res.road.n),sv={c:mp.getCenter(),z:mp.getZoom(),b:mp.getBearing(),p:mp.getPitch()},
  A=[['Kuş bakışı',0,0],['İzometrik (güneybatı)',45,55],['Ön cephe (yola göre)',rb,55],['Doğu',270,55],['Kuzey',180,55],['Batı',90,55]],out=[],strip=[],cevre=null,i,pr=Promise.resolve();
  $('iTh').innerHTML='';$('iWarn').textContent='Yakalanıyor… (14 kare)';
  A.forEach(function(a){pr=pr.then(function(){return shot(a[0],a[1],a[2],1280,720);}).then(function(u){out.push({ad:a[0],u:u});addTh(u,a[0]);});});
  for(i=0;i<8;i++)(function(k){pr=pr.then(function(){return shot('360° şerit '+(k*45)+'°',k*45,58,640,360);}).then(function(u){strip.push({ad:k*45+'°',u:u});addTh(u,'serit-'+k*45);});})(i);
  if(hasEnv())pr=pr.then(function(){var b=base0(rb);camV(rb,0,-1.6,b.Z0,b.C0);return idle();}).then(function(ok){if(!ok)throw new Error('Harita karoları zamanında yüklenemedi (ağ/CORS).');
    cevre=compose(1280,720,'Çevre ve erişim',{labels:0,v:{k:'poi',u:1}});addTh(cevre,'cevre');});
  pr.then(function(){save(out,strip,cevre);$('iWarn').textContent='✓ 6 görsel + 8 karelik şerit'+(cevre?' + çevre görseli':'')+' yakalandı';})
   .catch(function(e){$('iWarn').textContent='⚠ '+e.message;})
   .then(function(){mp.jumpTo({center:sv.c,zoom:sv.z,bearing:sv.b,pitch:sv.p});if(was)DP3D.toggleOrbit();});}
function sentences(t){var a=String(t||'').match(/[^.!?\n]+[.!?]?/g)||[];return a.map(function(x){return x.trim();}).filter(function(x){return x.length>15&&/\d/.test(x);}).slice(0,3).map(function(x){return x.slice(0,300);});}
function readKot(){var pts=[];String($('iKk').value||'').split('\n').forEach(function(l){var m=l.match(/^\s*(\d+)\s+(-?\d+(?:[.,]\d+)?)/);if(m)pts.push({n:+m[1],z:num(m[2])});});
  var k={yol:num($('iYk').value),arka:num($('iAk').value),sifir:num($('iSk').value),pts:pts,hmax:num($('iHmax').value),baz:$('iHb').value};
  k.var=k.yol!=null||k.arka!=null||k.sifir!=null||pts.length>0;return k;}
function veri(){var r=S.res,v=S.vals,n=S.kat||r.katSayisi,kt=S.kinp&&S.kinp.var?IMAR.kotHesap(r,S.kinp,n):null;S.alint=sentences($('iTB').value);
  return {belge:{tur:$('iBt').value,belediye:$('iBe').value,no:$('iBn').value,tarih:$('iBd').value,planFonksiyonu:$('iPf').value,nizam:$('iNz').value},kaynak:$('iSrc').value,onayli:$('iOk').checked,vals:v,
    kat:n,katYuk:r.katYuk,hesap:{parselAlan:r.parselAlan,cekmeAlan:r.cekmeAlan,taban:r.taban,tabanW:r.tabanW,tabanD:r.tabanD,toplam:n*r.taban,yukseklik:n*r.katYuk},
    adimlar:r.adimlar,uyarilar:r.uyarilar,yolKenar:v.yolKenar+1,
    kenarlar:r.kenarlar.map(function(E,i){return {i:i+1,len:E.len,rol:r.roller[i],cekme:v.cekme[r.roller[i]]};}),
    kot:kt?{mod:kt.mod,egim:kt.egim,dH:kt.dH,base:kt.base,baseKaynak:kt.baseKaynak,kaynak:$('iSrc').value,yol:S.kinp.yol,arka:S.kinp.arka,sifir:S.kinp.sifir,baz:S.kinp.baz,pts:S.kinp.pts}:null,
    kesit:kt?kt.kesit:null,iso:(S.iso&&S.iso.length)?S.iso.map(function(q){return q.min;}):null,alintilar:S.alint,pois:(S.pois||[]).map(function(q){return {ad:q.ad,kat:q.kat,mesafeM:q.mesafeM,sureDk:q.sureDk,kaynak:q.kaynak};})};}
function save(out,strip,cevre){var id=String(S.pid||'parsel'),rec={parselId:id,t:Date.now(),veri:veri(),gorseller:out,serit:strip,cevre:cevre||null};
  try{localStorage.setItem('imar3d.ozet',JSON.stringify({t:rec.t,parselId:id,gorselSayisi:out.length,aciAdlari:out.map(function(o){return o.ad;}),seritKare:strip.length}));}catch(e){console.warn('[imar-3d] özet localStorage\'a yazılamadı',e);}
  try{var rq=indexedDB.open('imar3d',1);rq.onupgradeneeded=function(){rq.result.createObjectStore('sonuc');};
    rq.onsuccess=function(){try{var tx=rq.result.transaction('sonuc','readwrite');tx.objectStore('sonuc').put(rec,id);
      tx.onerror=function(){console.error('[imar-3d] IndexedDB yazma hatası',tx.error);$('iWarn').textContent+=' ⚠ Depolama yazılamadı (kota dolu olabilir): PDF\'e imar eki eklenmez.';};}catch(e){console.error('[imar-3d] IndexedDB işlem hatası',e);$('iWarn').textContent+=' ⚠ Sonuç depolanamadı: '+e.message;}};
    rq.onerror=function(){console.error('[imar-3d] IndexedDB açılamadı',rq.error);$('iWarn').textContent+=' ⚠ Sonuç depolanamadı (IndexedDB kapalı olabilir): PDF\'e imar eki eklenmez.';};}catch(e){console.error('[imar-3d] IndexedDB desteklenmiyor',e);$('iWarn').textContent+=' ⚠ Sonuç depolanamadı: '+e.message;}}

/* ── Kot uyarısı ── */
function kotWarn(){var k=S.kinp;S.kotTxt='';if(!k||!k.var)return;var kt=IMAR.kotHesap(S.res,k,S.kat||S.res.katSayisi);if(!kt)return;
  S.kotTxt='Kot ('+(kt.mod==='duzlem'?'düzlem uydurma':kt.mod==='iki-nokta'?'yol→arka':'düz')+'): eğim %'+f(kt.egim)+' · ΔH '+f(kt.dH,2)+' m · ±0,00 = '+f(kt.base,2)+' ('+kt.baseKaynak+'). '+(kt.dH>=0.05?'3B sahnede zemin belge kotlarına göre kademeli (şematik) çizildi; ':'3B sahnede zemin düz; ')+'kesit PDF\'e eklenir.';
  var w=kt.uyari.slice();if(S.topo&&S.topo.slope!=null&&Math.abs(kt.egim-S.topo.slope)>5)w.push('Kaynaklar tutarsız: belge kotu eğimi %'+f(kt.egim)+', Horn eğimi %'+f(S.topo.slope)+'. Belge öncelikli; hangisinin geçerli olduğuna siz karar verin.');
  if(w.length)$('iWarn').innerHTML+='<br>'+w.map(esc).join('<br>');sumTxt();}

/* ── Belge / plan notu okuma ── */
var PDFJS='https://cdnjs.cloudflare.com/ajax/libs/pdf.js/3.11.174/pdf.min.js',PDFW='https://cdnjs.cloudflare.com/ajax/libs/pdf.js/3.11.174/pdf.worker.min.js',
  MAP={taks:['iTaks'],kaks:['iKaks'],hmax:['iHmax'],katAdedi:['iKat'],cekmeOn:['iCo'],cekmeArka:['iCa'],cekmeYan:['iCs','iCl']};
function loadPdf(){if(window.pdfjsLib)return Promise.resolve();return new Promise(function(ok,no){var s=document.createElement('script');s.src=PDFJS;
  s.onload=function(){try{pdfjsLib.GlobalWorkerOptions.workerSrc=PDFW;ok();}catch(e){no(e);}};s.onerror=function(){no(new Error('pdf.js yüklenemedi'));};document.head.appendChild(s);});}
function readImg(file,max){return new Promise(function(ok,no){var r=new FileReader();r.onload=function(){var im=new Image();im.onload=function(){var q=Math.min(1,max/Math.max(im.width,im.height)),c=document.createElement('canvas');
  c.width=Math.round(im.width*q);c.height=Math.round(im.height*q);c.getContext('2d').drawImage(im,0,0,c.width,c.height);ok(c.toDataURL('image/jpeg',.8));};im.onerror=function(){no(new Error('Görsel açılamadı'));};im.src=r.result;};
  r.onerror=function(){no(new Error('Dosya okunamadı'));};r.readAsDataURL(file);});}
function renderPages(doc,n){var out=[],p=Promise.resolve(),i;for(i=1;i<=Math.min(n,3);i++)(function(k){p=p.then(function(){return doc.getPage(k);}).then(function(pg){
  var vp=pg.getViewport({scale:1.5}),c=document.createElement('canvas');c.width=vp.width;c.height=vp.height;return pg.render({canvasContext:c.getContext('2d'),viewport:vp}).promise.then(function(){out.push(c.toDataURL('image/jpeg',.8));});});})(i);return p.then(function(){return out;});}
function readFile(slot,inp){var f=inp.files&&inp.files[0],M=$('iWarn');if(!f)return;S.pend=S.pend||{};S.pend[slot]=[];
  if(/\.pdf$/i.test(f.name)||/pdf/i.test(f.type)){M.textContent='PDF okunuyor…';
    loadPdf().then(function(){return f.arrayBuffer();}).then(function(b){return pdfjsLib.getDocument({data:b}).promise;}).then(function(doc){var n=Math.min(doc.numPages,5),ps=[],i;
      for(i=1;i<=n;i++)ps.push(doc.getPage(i).then(function(pg){return pg.getTextContent();}).then(function(tc){return tc.items.map(function(x){return x.str;}).join(' ');}));
      return Promise.all(ps).then(function(a){var t=a.join('\n\n').replace(/[ \t]+/g,' ').trim();
        if(t.length>=40){$('iT'+slot).value=t.slice(0,4000);M.textContent='PDF metin katmanı okundu (OCR / model çağrılmadı). Metni kontrol edip "Sayıları çıkar"a basın.';return;}
        return renderPages(doc,n).then(function(im){S.pend[slot]=im;M.textContent='Taranmış PDF: metin katmanı yok. "Groq ile oku" (onay istenir) kullanın veya alanları elle girin.';});});})
    .catch(function(e){M.textContent='⚠ PDF okunamadı ('+e.message+'); metni yapıştırın veya elle girin.';});return;}
  if(/^image\//.test(f.type)){readImg(f,1600).then(function(u){S.pend[slot]=[u];M.textContent='Fotoğraf hazır. "Groq ile oku" (onay istenir) veya metni elle yazın.';}).catch(function(e){M.textContent='⚠ '+e.message;});}
  else M.textContent='Desteklenmeyen dosya türü; metni yapıştırın.';}
function extract(slot){var t=$('iT'+slot).value;S.cand=(S.cand||[]).filter(function(x){return x.slot!==slot;}).concat(IMAR.cikar(t).map(function(c){c.slot=slot;return c;}));
  var got={};S.cand.forEach(function(x){got[x.alan]=1;});var ms=[['taks','TAKS'],['kaks','KAKS'],['hmax','Hmax'],['cekmeOn','ön/yol çekmesi'],['cekmeYan','yan çekme'],['cekmeArka','arka çekme']].filter(function(q){return !got[q[0]];}).map(function(q){return q[1];});
  $('iWarn').textContent=S.cand.filter(function(x){return x.slot===slot;}).length?'Aday değerler listelendi; her birini belgeden kontrol edip "Uygula" deyin.'+(ms.length?' Metinde sayısal değeri olmayanlar: '+ms.join(', ')+' — elle girin.':''):'Metinde tanınan imar değeri bulunamadı; elle girin.';renderCand();}
function renderCand(){var a=S.cand||[],h='';a.forEach(function(c,i){var conf=a.some(function(d){return d.slot!==c.slot&&d.alan===c.alan&&d.deger!==c.deger;});
  h+='<div>'+esc(c.slot)+' · '+esc(c.konu)+': <b>'+esc(f(c.deger,3))+' '+esc(c.birim||'')+'</b> — “'+esc(c.kaynakMetin)+'”'+(conf?' <span class="imarR">ÇELİŞKİ A/B</span>':'')+(MAP[c.alan]?' <button class="b" data-i="'+i+'">Uygula</button>':'')+'</div>';});
  $('iCand').innerHTML=h;}
function applyCand(i){var c=(S.cand||[])[i];if(!c||!MAP[c.alan])return;MAP[c.alan].forEach(function(id){$(id).value=String(c.deger).replace('.',',');});$('iSrc').value='belge';$('iOk').checked=false;lock(true);
  $('iWarn').textContent=c.konu+' uygulandı. Değerleri kontrol edip yeniden hesaplayın ve onay kutusunu işaretleyin.';}
function groq(slot){var key='',M=$('iWarn');try{key=localStorage.getItem('dpg')||'';}catch(e){console.warn('[imar-3d] Groq anahtarı okunamadı',e);}
  var txt=$('iT'+slot).value.trim(),imgs=(S.pend&&S.pend[slot])||[];
  if(!key){M.textContent='Groq anahtarı yok (ana uygulamada tanımlayın); metni yapıştırın veya alanları elle girin.';return;}
  if(!txt&&!imgs.length){M.textContent='Önce metin yapıştırın veya dosya seçin.';return;}
  if(!confirm('Belge '+(imgs.length?'görseli':'metni')+' Groq\'a (üçüncü taraf bulut) gönderilecek. Belgede malik adı, T.C. kimlik no gibi kişisel veri olabilir. Devam edilsin mi?'))return;
  M.textContent='Groq okuyor…';var H={'Authorization':'Bearer '+key,'Content-Type':'application/json'};
  fetch('https://api.groq.com/openai/v1/models',{headers:H}).then(function(r){return r.json();}).then(function(j){var ids=(j.data||[]).map(function(x){return x.id;}),model=null;
    if(imgs.length){model=ids.indexOf('qwen/qwen3.8-27b')>-1?'qwen/qwen3.8-27b':null;if(!model)throw new Error('Görsel okuma şu an yok; alanları elle girin.');}
    else model=ids.indexOf('openai/gpt-oss-120b')>-1?'openai/gpt-oss-120b':(ids.filter(function(x){return /gpt-oss/.test(x);})[0]||null);
    if(!model)throw new Error('Uygun Groq modeli bulunamadı.');
    var pr='Aşağıdaki imar belgesi/plan notundan YALNIZCA belgede açıkça yazan değerleri çıkar. Tahmin etme; olmayan alanı ekleme. Yalnızca JSON döndür: {"hamMetin":"okunan metin","alanlar":[{"konu":"TAKS|KAKS|Hmax|kat|çekme|diğer","deger":0,"birim":"","kaynakMetin":"belgeden aynen alıntı"}]}',
      content=imgs.length?[{type:'text',text:pr}].concat(imgs.slice(0,3).map(function(u){return {type:'image_url',image_url:{url:u}};})):pr+'\n\nMETİN:\n'+txt,
      body={model:model,temperature:0,max_tokens:1500,messages:[{role:'user',content:content}]};if(/gpt-oss/.test(model))body.reasoning_effort='low';
    return fetch('https://api.groq.com/openai/v1/chat/completions',{method:'POST',headers:H,body:JSON.stringify(body)}).then(function(r){return r.json().then(function(d){if(!r.ok)throw new Error((d&&d.error&&d.error.message)||('HTTP '+r.status));return d;});});})
  .then(function(d){var t=(d.choices&&d.choices[0]&&d.choices[0].message&&d.choices[0].message.content)||'',m=t.match(/\{[\s\S]*\}/),j=null,ok=0,bad=0,add=[];try{j=JSON.parse(m?m[0]:t);}catch(e){console.warn('[imar-3d] Groq yanıtı JSON değil',e,t.slice(0,200));}
    if(!j)throw new Error('Yanıt JSON değil.');if(imgs.length&&j.hamMetin)$('iT'+slot).value=String(j.hamMetin).slice(0,4000);
    (j.alanlar||[]).forEach(function(a){var dv=typeof a.deger==='number'?a.deger:pn(a.deger),q={deger:dv,kaynakMetin:String(a.kaynakMetin||'')};
      if(!IMAR.dogrula(q,imgs.length?null:txt)){bad++;return;}ok++;var ks=String(a.konu||''),kk=q.kaynakMetin,al=/^TAKS/i.test(ks)?'taks':/^KAKS|emsal/i.test(ks)?'kaks':/^Hmax/i.test(ks)?'hmax':/^kat/i.test(ks)?'katAdedi':
        /çekme/i.test(ks)?(/arka/i.test(kk)?'cekmeArka':/yan/i.test(kk)?'cekmeYan':/(^|\s)ön/i.test(kk)?'cekmeOn':null):null;
      add.push({slot:slot,konu:ks||'diğer',alan:al,deger:dv,birim:a.birim||'',kaynakMetin:q.kaynakMetin});});
    S.cand=(S.cand||[]).filter(function(x){return x.slot!==slot;}).concat(add);S.pend[slot]=[];renderCand();
    M.textContent='Groq: '+ok+' değer doğrulandı'+(bad?', '+bad+' değer kaynak metinde geçmediği için reddedildi':'')+'. Kontrol edip "Uygula" deyin.';})
  .catch(function(e){M.textContent='⚠ '+e.message;});}

/* ── POI + video ── */
function poiList(a,pr){var out=[];(a||[]).forEach(function(q){if(!q||!isFinite(q.lat)||!isFinite(q.lng))return;var dx=(q.lng-pr.lng0)*pr.kx,dy=(q.lat-pr.lat0)*pr.ky;
  out.push({ad:String(q.ad||q.name||'').slice(0,40),kat:q.kat||q.type||'',lat:+q.lat,lng:+q.lng,mesafeM:Math.round(q.mesafeM!=null?q.mesafeM:Math.sqrt(dx*dx+dy*dy)),sureDk:q.sureDk==null?null:q.sureDk,kaynak:q.kaynak||'OSM'});});
  out.sort(function(a,b){return a.mesafeM-b.mesafeM;});return out.slice(0,6);}
var V=null,SC=[['parsel',3],['cap',4],['cekme',5],['yap',3],['bina',6],['d360',10],['poi',8],['ozet',4],['cta',3]];
function vidPlan(){var pl=[],t=0;SC.forEach(function(s){if(s[0]==='poi'&&!hasEnv())return;pl.push({k:s[0],d:s[1]*1000,t0:t});t+=s[1]*1000;});pl.tot=t;return pl;}
function ez(x){return x<.5?2*x*x:1-Math.pow(-2*x+2,2)/2;}
function floorsData(k){var res=S.res,kh=res.katYuk,rl=ll(res.rect,res.ref),fs=[],i,n=S.kat||res.katSayisi,full=Math.floor(k),pt=k-full,z0=S.zoff||0;
  for(i=0;i<Math.min(full,n);i++)fs.push(poly(rl,{b:z0+i*kh,h:z0+(i+1)*kh-0.12,c:i%2?'#e2e8f0':'#f8fafc'}));
  if(full<n&&pt>0.02)fs.push(poly(rl,{b:z0+full*kh,h:z0+full*kh+Math.max(.3,pt*kh)-.1,c:full%2?'#e2e8f0':'#f8fafc'}));return {type:'FeatureCollection',features:fs};}
function setVis(id,on){try{mp.setLayoutProperty(id,'visibility',on?'visible':'none');}catch(e){console.warn('[imar-3d] katman görünürlüğü ayarlanamadı: '+id,e);}}
function recVideo(){
  if(V){V.stop=true;return;}
  var M=$('iWarn');if(!S.res||!S.res.ok||!$('iOk').checked||S.bekleyen){M.textContent='Önce hesaplayın ve değerleri onaylayın.';return;}
  if(!window.MediaRecorder){M.textContent='⚠ Bu tarayıcı kayıt desteklemiyor';return;}
  var L=$('iVf').value==='16:9',W=L?1920:1080,H=L?1080:1920,plan=vidPlan(),tot=plan.tot,rb=bear(S.res.road.n),was=pause(),b0=base0(rb),Z0=b0.Z0,C0=b0.C0,
    sv={c:mp.getCenter(),z:mp.getZoom(),b:mp.getBearing(),p:mp.getPitch()},nm=plan.map(function(x){return x.k;}),oi=function(k){return nm.indexOf(k);},n=S.kat||S.res.katSayisi,pr=Promise.resolve();
  V={stop:false};$('iVid').textContent='■ Durdur';M.textContent='Harita karoları ısıtılıyor…';
  function finish(){mp.jumpTo({center:sv.c,zoom:sv.z,bearing:sv.b,pitch:sv.p});setVis('imarBand',true);setVis('imarYap',true);setVis('imarZemin',true);setVis('imarBina',true);drawBuilding(n);V=null;$('iVid').textContent='🎬 Video kaydet (≈46 sn)';if(was)DP3D.toggleOrbit();}
  [[rb,0,.35],[rb,55,0],[rb,58,0],[rb,40,-1.6]].forEach(function(w){pr=pr.then(function(){camV(w[0],w[1],w[2],Z0,C0);return idle();}).then(function(ok){if(!ok)throw new Error('Harita karoları yüklenemedi; video başlatılmadı.');});});
  pr.then(function(){return new Promise(function(done){
    var o=document.createElement('canvas');o.width=W;o.height=H;
    var mt=['video/webm;codecs=vp9','video/webm','video/mp4;codecs=avc1'].filter(function(t){return MediaRecorder.isTypeSupported(t);})[0],chunks=[],rec;
    if(!mt)throw new Error('Desteklenen video biçimi yok.');
    rec=new MediaRecorder(o.captureStream(30),{mimeType:mt,videoBitsPerSecond:12e6});
    rec.ondataavailable=function(e){if(e.data.size)chunks.push(e.data);};
    rec.onstop=function(){var a=document.createElement('a');a.href=URL.createObjectURL(new Blob(chunks,{type:mt}));a.download='imar-simulasyon-'+(L?'16x9':'9x16')+'-'+Date.now()+(/mp4/.test(mt)?'.mp4':'.webm');document.body.appendChild(a);a.click();a.remove();
      M.textContent=(V&&V.stop?'■ Durduruldu; ':'✓ ')+'Video indirildi ('+W+'×'+H+', '+Math.round(tot/1000)+' sn)';done();};
    var vis={},lastK=-9;rec.start(500);var t0=performance.now();
    (function loop(){var t=performance.now()-t0;if(V.stop||t>=tot){rec.stop();return;}
      var idx=0;while(idx<plan.length-1&&t>=plan[idx].t0+plan[idx].d)idx++;var sc=plan[idx],u=Math.min(1,(t-sc.t0)/sc.d),k=sc.k,i=idx,b=rb,p,zo,la=0,bl=false,
        e5=plan[oi('bina')].t0+plan[oi('bina')].d;
      if(i<=oi('bina')){var g=Math.min(1,t/e5);p=55*ez(g);zo=.35*(1-ez(g));}
      else if(k==='d360'){b=rb+360*ez(u);p=58;zo=0;}
      else if(k==='poi'){p=58-18*ez(u);zo=-1.6*ez(u);}
      else{var hp=oi('poi')>-1;p=hp?40:58;zo=hp?-1.6:0;}
      camV(b,p,zo,Z0,C0);
      var on={imarBand:i>=oi('cekme'),imarYap:i>=oi('yap'),imarZemin:i>=oi('yap'),imarBina:i>=oi('bina')};Object.keys(on).forEach(function(id){if(vis[id]!==on[id]){vis[id]=on[id];setVis(id,on[id]);}});
      if(k==='cekme')la=ez(u);else if(k==='yap'||k==='bina'||k==='d360')la=1;bl=(k==='bina'||k==='d360');
      var fl=k==='bina'?n*ez(u):(i>oi('bina')?n:0),key=Math.round(fl*8);if(key!==lastK){lastK=key;setSrc('imarBina',floorsData(fl));}
      paint(o,W,H,'İmar simülasyonu',{labels:la,bl:false,v:{k:k,u:u}});requestAnimationFrame(loop);})();
  });}).catch(function(e){M.textContent='⚠ '+e.message;}).then(finish);}

/* ── Başlatma: dp-3d haritası hazır olunca ── */
IMAR.init=function(m){
  mp=m;var p=window.DP&&DP.cur&&DP.cur();if(!p||$('imarP'))return;
  var rg=IMAR.ringOf(p.feature.geometry);if(!rg)return;
  var pr=IMAR.project(rg.ring),E=IMAR.kenarlar(pr.xy),pre=window.IMAR_PRE||{},i,b=[1e9,1e9,-1e9,-1e9];
  pr.xy.forEach(function(q){var g=IMAR.unproject(pr,q);b[0]=Math.min(b[0],g[0]);b[1]=Math.min(b[1],g[1]);b[2]=Math.max(b[2],g[0]);b[3]=Math.max(b[3],g[1]);});
  S={ring:rg.ring,multi:rg.multi,delik:rg.delik,pid:p.id,bbox:[[b[0],b[1]],[b[2],b[3]]],topo:p.topo||pre.topo||null,bekleyen:false,res0:{kenarlar:E,ref:pr}};
  S.pois=poiList(pre.pois,pr);S.iso=isoList(pre.iso);S.ada=p.ada;S.parsel=p.parsel;S.cand=[];S.pend={};
  var d=panel();$('dp3d').appendChild(d);
  $('iYol').innerHTML=E.map(function(e,i){return '<option value="'+i+'">Kenar '+(i+1)+' ('+e.len.toFixed(1).replace('.',',')+' m)</option>';}).join('');
  var im=pre.imar||{},pv=function(k){var o=im[k];return o&&o.deger!=null?String(o.deger):'';},bek=[];
  Object.keys(im).forEach(function(k){if(im[k]&&im[k].onayli===false)bek.push(k);});
  if(pre.imar){$('iTaks').value=pv('TAKS');$('iKaks').value=pv('KAKS');$('iHmax').value=pv('Hmax');$('iKat').value=pv('katAdedi');$('iKy').value=pv('katYuksekligi');
    $('iCo').value=pv('cekmeOn');$('iCa').value=pv('cekmeArka');$('iCs').value=pv('cekmeSag');$('iCl').value=pv('cekmeSol');
    $('iBe').value=pv('belediye');$('iBn').value=pv('belgeNo');$('iBd').value=pv('belgeTarihi');
    if(bek.length){S.bekleyen=true;$('iWarn').textContent='Onay bekleyen alan var ('+bek.join(', ')+'): çekim yapılamaz.';}}
  mp.addSource('imarBand',{type:'geojson',data:emp()});mp.addSource('imarYap',{type:'geojson',data:emp()});
  mp.addSource('imarYol',{type:'geojson',data:emp()});mp.addSource('imarBina',{type:'geojson',data:emp()});
  mp.addLayer({id:'imarBand',type:'fill',source:'imarBand',paint:{'fill-color':'#f97316','fill-opacity':.35}});
  mp.addLayer({id:'imarYap',type:'fill',source:'imarYap',paint:{'fill-color':'#14b8a6','fill-opacity':.55}});
  mp.addLayer({id:'imarYapL',type:'line',source:'imarYap',paint:{'line-color':'#fff','line-width':2,'line-dasharray':[2,2]}});
  mp.addLayer({id:'imarYol',type:'line',source:'imarYol',paint:{'line-color':'#ef4444','line-width':6}});
  mp.addSource('imarZemin',{type:'geojson',data:emp()});
  mp.addLayer({id:'imarZemin',type:'fill-extrusion',source:'imarZemin',paint:{'fill-extrusion-color':'#d6c7a1','fill-extrusion-base':0,'fill-extrusion-height':['get','h'],'fill-extrusion-opacity':.6}});
  mp.addLayer({id:'imarBina',type:'fill-extrusion',source:'imarBina',paint:{'fill-extrusion-color':['get','c'],'fill-extrusion-base':['get','b'],'fill-extrusion-height':['get','h'],'fill-extrusion-opacity':.92}});
  drawEdges();
  $('iYol').onchange=drawEdges;$('iGo').onclick=go;$('iDon').onclick=function(){DP3D.toggleOrbit();};
  $('iOk').onchange=function(){if(S.res&&S.res.ok)lock(false);else{$('iCap').disabled=$('iAll').disabled=true;}};
  $('iCap').onclick=capOne;$('iAll').onclick=capAll;
  $('iKatS').oninput=function(){drawBuilding(+this.value);};
  $('iXA').onclick=function(){extract('A');};$('iXB').onclick=function(){extract('B');};$('iGA').onclick=function(){groq('A');};$('iGB').onclick=function(){groq('B');};
  $('iFA').onchange=function(){readFile('A',this);};$('iFB').onchange=function(){readFile('B',this);};$('iVid').onclick=recVideo;
  $('iCand').onclick=function(e){var i=e.target&&e.target.getAttribute&&e.target.getAttribute('data-i');if(i!=null)applyCand(+i);};
  $('iPoiI').textContent=hasEnv()?(S.pois.length+' çevre noktası'+(S.iso.length?' · araçla ulaşım alanı ('+S.iso.map(function(q){return q.min+' dk';}).join('/')+')':'')+' · video 46 sn'):'Çevre verisi yok: POI sahnesi atlanır (video 38 sn).';
  $('iKy').oninput=function(){$('iKyB').innerHTML=this.value?'':'<span class="imarR">VARSAYIM 3 m</span>';};$('iKy').oninput();
};
/* DP3D.open() sonrası harita hazır olunca paneli kur */
if(root.DP3D&&DP3D.open&&DP3D.onReady){var o=DP3D.open;DP3D.open=function(){var r=o.apply(this,arguments);DP3D.onReady(IMAR.init);return r;};}
})(typeof window!=='undefined'?window:globalThis);
