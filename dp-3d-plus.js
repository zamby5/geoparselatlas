/* dp-3d-plus.js — Parseldrone 3B Vaziyet / Eğim / Köşe Kotu / Gezinti eklentisi (Modül A–E).
   dp-3d.js'ten SONRA yüklenir; mevcut dosyalara dokunmaz (yalnızca DP3D.open sarmalanır, panel #dp3d içine eklenir).
   Kotlar MapLibre arazi katmanının (AWS Terrarium DEM) sorgusundan gelir: YAKLAŞIK ön çalışma verisidir. */
(function(root){
'use strict';
var K=Math.PI/180,R=6371008.8,
  DISC='Yaklaşık kot (DEM/SRTM tabanlı, ön çalışma) — ölçülmüş halihazır/aplikasyon kotu değildir. Çıktılar resmi imar durumu, ruhsat veya keşif belgesi yerine geçmez.';
var PU={DISC:DISC};

/* ═══ Saf hesap fonksiyonları (Node'da test edilir) ═══ */
/* Ters Mercator ailesi: GRS80/WGS84 üzerinde Krüger n-serisi (Karney 2011). TUREF/ITRF96 TM: k0=1, FE=500000, DOM=3° katı. */
PU.tm=function(lng,lat,dom,k0,fe){var a=6378137,f=1/298.257222101,n=f/(2-f),n2=n*n,n3=n2*n,n4=n2*n2,
  A=a/(1+n)*(1+n2/4+n4/64),al=[n/2-2*n2/3+5*n3/16+41*n4/180,13*n2/48-3*n3/5+557*n4/1440,61*n3/240-103*n4/140,49561*n4/161280],
  p=lat*K,l=(lng-dom)*K,s=Math.sin(p),c=2*Math.sqrt(n)/(1+n),t=Math.sinh(Math.atanh(s)-c*Math.atanh(c*s)),
  xi=Math.atan2(t,Math.cos(l)),et=Math.atanh(Math.sin(l)/Math.sqrt(1+t*t)),X=xi,Y=et,j;
  for(j=1;j<=4;j++){X+=al[j-1]*Math.sin(2*j*xi)*Math.cosh(2*j*et);Y+=al[j-1]*Math.cos(2*j*xi)*Math.sinh(2*j*et);}
  return {e:(fe==null?500000:fe)+(k0==null?1:k0)*A*Y,n:(k0==null?1:k0)*A*X};};
PU.domOf=function(lng){return Math.round(lng/3)*3;};
PU.project=function(ring){var pts=ring.slice(),i,lat0=0,lng0=0;
  if(pts.length>1&&pts[0][0]===pts[pts.length-1][0]&&pts[0][1]===pts[pts.length-1][1])pts.pop();
  for(i=0;i<pts.length;i++){lng0+=pts[i][0];lat0+=pts[i][1];}lng0/=pts.length;lat0/=pts.length;
  var kx=R*K*Math.cos(lat0*K),ky=R*K;
  return {ll:pts,xy:pts.map(function(p){return [(p[0]-lng0)*kx,(p[1]-lat0)*ky];}),lng0:lng0,lat0:lat0,kx:kx,ky:ky};};
PU.toLL=function(ref,p){return [ref.lng0+p[0]/ref.kx,ref.lat0+p[1]/ref.ky];};
function shoe(P){var a=0,i,j;for(i=0,j=P.length-1;i<P.length;j=i++)a+=P[j][0]*P[i][1]-P[i][0]*P[j][1];return a/2;}
/* ── DEM: Terrarium karolarından MUTLAK, abartısız kot. (MapLibre'in queryTerrainElevation'ı bu sürümde merkez kotuna göre ve abartılı döner; karo yoksa 0 verir.) ── */
PU.tileOf=function(lng,lat,z){var n=Math.pow(2,z),s=Math.sin(lat*K);return {x:(lng+180)/360*n,y:(0.5-Math.log((1+s)/(1-s))/(4*Math.PI))*n};};
PU.terrarium=function(r,g,b){return (r*256+g+b/256)-32768;};
/* fetchTile(z,x,y) → Promise<{data:Uint8ClampedArray RGBA, width}>. peek: yalnızca önbellekteki karolardan, eksikse null. get/getMany: karoları indirip bilineer örnekler. */
PU.demSampler=function(z,size,fetchTile){var cache={};
  function key(x,y){return x+'/'+y;}
  function px(gi,gj){var tx=Math.floor(gi/size),ty=Math.floor(gj/size),t=cache[key(tx,ty)];if(!t||!t.data)return null;var o=((gj-ty*size)*size+(gi-tx*size))*4;return PU.terrarium(t.data[o],t.data[o+1],t.data[o+2]);}
  function corners(lng,lat){var c=PU.tileOf(lng,lat,z),gx=c.x*size-0.5,gy=c.y*size-0.5,i0=Math.floor(gx),j0=Math.floor(gy);return {i0:i0,j0:j0,fx:gx-i0,fy:gy-j0};}
  function need(lng,lat){var c=corners(lng,lat),set={},k=[[0,0],[1,0],[0,1],[1,1]];k.forEach(function(d){var tx=Math.floor((c.i0+d[0])/size),ty=Math.floor((c.j0+d[1])/size);set[key(tx,ty)]=[tx,ty];});return Object.keys(set).map(function(q){return set[q];});}
  function peek(lng,lat){var c=corners(lng,lat),a=px(c.i0,c.j0),b=px(c.i0+1,c.j0),d=px(c.i0,c.j0+1),e=px(c.i0+1,c.j0+1);if(a==null||b==null||d==null||e==null)return null;return (a*(1-c.fx)+b*c.fx)*(1-c.fy)+(d*(1-c.fx)+e*c.fx)*c.fy;}
  function load(tx,ty){var k=key(tx,ty);if(cache[k])return cache[k].p;var en=cache[k]={data:null,p:null};
    en.p=Promise.resolve().then(function(){return fetchTile(z,tx,ty);}).then(function(img){if(!img||!img.data||img.data.length<size*size*4)throw new Error('geçersiz karo verisi '+z+'/'+tx+'/'+ty);en.data=img.data;}).catch(function(e){delete cache[k];throw e;});return en.p;}
  function getMany(lls){var set={},errs=[];lls.forEach(function(q){need(q[0],q[1]).forEach(function(t){set[key(t[0],t[1])]=t;});});
    return Promise.all(Object.keys(set).map(function(k){return load(set[k][0],set[k][1]).catch(function(e){errs.push(e);});})).then(function(){var out=lls.map(function(q){return peek(q[0],q[1]);});out.errors=errs;return out;});}
  return {peek:peek,getMany:getMany,get:function(lng,lat){return getMany([[lng,lat]]).then(function(a){return a[0];});},cacheSize:function(){return Object.keys(cache).length;}};};
PU.alan=function(P){return Math.abs(shoe(P));};
PU.merkez=function(P){var a=shoe(P),cx=0,cy=0,i,j,q;if(Math.abs(a)<1e-9){P.forEach(function(p){cx+=p[0]/P.length;cy+=p[1]/P.length;});return [cx,cy];}
  for(i=0,j=P.length-1;i<P.length;j=i++){q=P[j][0]*P[i][1]-P[i][0]*P[j][1];cx+=(P[j][0]+P[i][0])*q;cy+=(P[j][1]+P[i][1])*q;}return [cx/(6*a),cy/(6*a)];};
function pip(P,x,y){var c=false,i,j,a,b;for(i=0,j=P.length-1;i<P.length;j=i++){a=P[i];b=P[j];if((a[1]>y)!==(b[1]>y)&&x<(b[0]-a[0])*(y-a[1])/(b[1]-a[1])+a[0])c=!c;}return c;}
PU.pip=pip;
/* Kütle köşeleri: merkez c, en w (m), boy l (m), boy ekseni yönü th (kuzeyden saat yönünde, derece). M1..M4 saat yönünün tersi. */
PU.kutle=function(c,w,l,th){var lx=Math.sin(th*K),ly=Math.cos(th*K),wx=Math.cos(th*K),wy=-Math.sin(th*K),h=w/2,g=l/2;
  return [[c[0]-h*wx-g*lx,c[1]-h*wy-g*ly],[c[0]+h*wx-g*lx,c[1]+h*wy-g*ly],[c[0]+h*wx+g*lx,c[1]+h*wy+g*ly],[c[0]-h*wx+g*lx,c[1]-h*wy+g*ly]];};
function segX(a,b,c,d){function o(p,q,r){return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0]);}return o(a,b,c)*o(a,b,d)<0&&o(c,d,a)*o(c,d,b)<0;}
PU.parseldeMi=function(P,M){var i,j,s=true;M.forEach(function(q){if(!pip(P,q[0],q[1]))s=false;});if(!s)return false;
  for(i=0;i<P.length;i++)for(j=0;j<4;j++)if(segX(P[i],P[(i+1)%P.length],M[j],M[(j+1)%4]))return false;return true;};
/* Kesit hattı (c noktasından, bearing yönünde) ile çokgen kenarlarının kesişim parametreleri (m), sıralı */
PU.kesisim=function(P,c,br){var d=[Math.sin(br*K),Math.cos(br*K)],out=[],i,a,b,ex,ey,den,t,u;
  for(i=0;i<P.length;i++){a=P[i];b=P[(i+1)%P.length];ex=b[0]-a[0];ey=b[1]-a[1];den=d[0]*ey-d[1]*ex;if(Math.abs(den)<1e-12)continue;
    t=((a[0]-c[0])*ey-(a[1]-c[1])*ex)/den;u=((a[0]-c[0])*d[1]-(a[1]-c[1])*d[0])/den;if(u>=0&&u<1)out.push(t);}
  return out.sort(function(x,y){return x-y;});};
/* Eğim: z[i][j] düğüm kotları (i: x yönü, j: y yönü), cs aralık. Hücre eğimi % ; köşe eksikse null. */
PU.egim=function(z,cs){var out=[],i,j,a,b,c,d,gx,gy;
  for(i=0;i<z.length-1;i++){out.push([]);for(j=0;j<z[i].length-1;j++){a=z[i][j];b=z[i+1][j];c=z[i][j+1];d=z[i+1][j+1];
    if(a==null||b==null||c==null||d==null){out[i].push(null);continue;}gx=((b+d)-(a+c))/(2*cs);gy=((c+d)-(a+b))/(2*cs);out[i].push(Math.sqrt(gx*gx+gy*gy)*100);}}
  return out;};
PU.SINIF=[[5,'#22c55e','%0–5'],[10,'#eab308','%5–10'],[20,'#f97316','%10–20'],[30,'#ef4444','%20–30'],[1e9,'#7f1d1d','%30+']];
PU.sinif=function(p){var i;for(i=0;i<PU.SINIF.length;i++)if(p<PU.SINIF[i][0])return i;return PU.SINIF.length-1;};
function tr(s){return String(s).replace(/ğ/g,'g').replace(/Ğ/g,'G').replace(/ü/g,'u').replace(/Ü/g,'U').replace(/ş/g,'s').replace(/Ş/g,'S').replace(/ı/g,'i').replace(/İ/g,'I').replace(/ö/g,'o').replace(/Ö/g,'O').replace(/ç/g,'c').replace(/Ç/g,'C').replace(/[^\x20-\x7E]/g,'?');}
PU.tr=tr;
function g(c,v){return c+'\n'+v+'\n';}
/* DXF R12 (AC1009, ASCII). Yalnızca LINE/POINT/TEXT (her görüntüleyicide açılır). VPORT + $EXTMIN/$EXTMAX ile açılışta veriye yakınlaşır.
   d: {parsel:[[x,y,z]],noktalar:[{ad,x,y,z}],kutle:{taban:[[x,y,z]],tepe:[[x,y,z]]}|null,kesit:{pts:[[x,y]],etiket}|null,notlar:[string],yukseklikMetin,notYeri:[x,y,z]}. Binary .dwg üretilmez. */
PU.dxf=function(d){var th=d.yukseklikMetin||1,E='',i,mn=[1e30,1e30,1e30],mx=[-1e30,-1e30,-1e30],LAY=[['PARSEL',7],['KOT',2],['KUTLE',1],['KESIT',5],['NOT',3]];
  function ext(x,y,z){mn[0]=Math.min(mn[0],x);mn[1]=Math.min(mn[1],y);mn[2]=Math.min(mn[2],z);mx[0]=Math.max(mx[0],x);mx[1]=Math.max(mx[1],y);mx[2]=Math.max(mx[2],z);}
  function line(l,a,b){ext(a[0],a[1],a[2]||0);ext(b[0],b[1],b[2]||0);E+=g(0,'LINE')+g(8,l)+g(10,a[0].toFixed(3))+g(20,a[1].toFixed(3))+g(30,(a[2]||0).toFixed(3))+g(11,b[0].toFixed(3))+g(21,b[1].toFixed(3))+g(31,(b[2]||0).toFixed(3));}
  function ring(l,P){for(var k=0;k<P.length;k++)line(l,P[k],P[(k+1)%P.length]);}
  function text(l,x,y,z,t,h){ext(x,y,z||0);E+=g(0,'TEXT')+g(8,l)+g(10,x.toFixed(3))+g(20,y.toFixed(3))+g(30,(z||0).toFixed(3))+g(40,h)+g(1,tr(t));}
  if(d.parsel&&d.parsel.length>2)ring('PARSEL',d.parsel);
  (d.noktalar||[]).forEach(function(p){ext(p.x,p.y,p.z);E+=g(0,'POINT')+g(8,'KOT')+g(10,p.x.toFixed(3))+g(20,p.y.toFixed(3))+g(30,p.z.toFixed(3));text('KOT',p.x+th*.4,p.y+th*.4,p.z,p.ad+'  '+p.z.toFixed(2)+' m',th);});
  if(d.kutle){ring('KUTLE',d.kutle.taban);ring('KUTLE',d.kutle.tepe);for(i=0;i<d.kutle.taban.length;i++)line('KUTLE',d.kutle.taban[i],d.kutle.tepe[i]);}
  if(d.kesit&&d.kesit.pts.length>1){for(i=0;i<d.kesit.pts.length-1;i++)line('KESIT',[d.kesit.pts[i][0],d.kesit.pts[i][1],0],[d.kesit.pts[i+1][0],d.kesit.pts[i+1][1],0]);
    text('KESIT',d.kesit.pts[0][0],d.kesit.pts[0][1]-th*3,0,d.kesit.etiket||'KESIT PROFILI (x: mesafe m, y: yaklasik kot m)',th);}
  var n0=d.notYeri||[0,0,0];(d.notlar||[]).forEach(function(n,k){text('NOT',n0[0],n0[1]-k*th*1.8,n0[2],n,th);});
  if(mn[0]>mx[0]){mn=[0,0,0];mx=[1,1,0];}
  var cx=(mn[0]+mx[0])/2,cy=(mn[1]+mx[1])/2,vh=Math.max((mx[1]-mn[1])*1.3,(mx[0]-mn[0])*1.3/1.34,10),
    p3=function(c,a){return g(c,a[0].toFixed(3))+g(c+10,a[1].toFixed(3))+g(c+20,a[2].toFixed(3));},s='';
  s+=g(0,'SECTION')+g(2,'HEADER')+g(9,'$ACADVER')+g(1,'AC1009')+g(9,'$DWGCODEPAGE')+g(3,'ANSI_1252')+g(9,'$INSBASE')+p3(10,[0,0,0])+g(9,'$EXTMIN')+p3(10,mn)+g(9,'$EXTMAX')+p3(10,mx)+
    g(9,'$LIMMIN')+g(10,(mn[0]-vh).toFixed(3))+g(20,(mn[1]-vh).toFixed(3))+g(9,'$LIMMAX')+g(10,(mx[0]+vh).toFixed(3))+g(20,(mx[1]+vh).toFixed(3))+g(9,'$HANDLING')+g(70,0)+
    g(9,'$TEXTSIZE')+g(40,th)+g(9,'$TEXTSTYLE')+g(7,'STANDARD')+g(9,'$CLAYER')+g(8,'0')+g(9,'$LUNITS')+g(70,2)+g(9,'$LUPREC')+g(70,3)+g(0,'ENDSEC');
  s+=g(0,'SECTION')+g(2,'TABLES');
  s+=g(0,'TABLE')+g(2,'VPORT')+g(70,1)+g(0,'VPORT')+g(2,'*ACTIVE')+g(70,0)+g(10,'0.0')+g(20,'0.0')+g(11,'1.0')+g(21,'1.0')+g(12,cx.toFixed(3))+g(22,cy.toFixed(3))+g(13,'0.0')+g(23,'0.0')+g(14,'0.5')+g(24,'0.5')+g(15,'0.5')+g(25,'0.5')+
    g(16,'0.0')+g(26,'0.0')+g(36,'1.0')+g(17,'0.0')+g(27,'0.0')+g(37,'0.0')+g(40,vh.toFixed(3))+g(41,'1.34')+g(42,'50.0')+g(43,'0.0')+g(44,'0.0')+g(50,'0.0')+g(51,'0.0')+g(71,0)+g(72,1000)+g(73,1)+g(74,3)+g(75,0)+g(76,0)+g(77,0)+g(78,0)+g(0,'ENDTAB');
  s+=g(0,'TABLE')+g(2,'LTYPE')+g(70,3)+g(0,'LTYPE')+g(2,'BYBLOCK')+g(70,0)+g(3,'')+g(72,65)+g(73,0)+g(40,'0.0')+g(0,'LTYPE')+g(2,'BYLAYER')+g(70,0)+g(3,'')+g(72,65)+g(73,0)+g(40,'0.0')+g(0,'LTYPE')+g(2,'CONTINUOUS')+g(70,0)+g(3,'Solid line')+g(72,65)+g(73,0)+g(40,'0.0')+g(0,'ENDTAB');
  s+=g(0,'TABLE')+g(2,'LAYER')+g(70,LAY.length+1)+g(0,'LAYER')+g(2,'0')+g(70,0)+g(62,7)+g(6,'CONTINUOUS');LAY.forEach(function(l){s+=g(0,'LAYER')+g(2,l[0])+g(70,0)+g(62,l[1])+g(6,'CONTINUOUS');});s+=g(0,'ENDTAB');
  s+=g(0,'TABLE')+g(2,'STYLE')+g(70,1)+g(0,'STYLE')+g(2,'STANDARD')+g(70,0)+g(40,'0.0')+g(41,'1.0')+g(50,'0.0')+g(71,0)+g(42,'2.5')+g(3,'txt')+g(4,'')+g(0,'ENDTAB');
  s+=g(0,'TABLE')+g(2,'VIEW')+g(70,0)+g(0,'ENDTAB')+g(0,'TABLE')+g(2,'UCS')+g(70,0)+g(0,'ENDTAB')+g(0,'TABLE')+g(2,'APPID')+g(70,1)+g(0,'APPID')+g(2,'ACAD')+g(70,0)+g(0,'ENDTAB')+g(0,'TABLE')+g(2,'DIMSTYLE')+g(70,0)+g(0,'ENDTAB')+g(0,'ENDSEC');
  s+=g(0,'SECTION')+g(2,'BLOCKS')+g(0,'ENDSEC')+g(0,'SECTION')+g(2,'ENTITIES')+E+g(0,'ENDSEC')+g(0,'EOF');return s;};
/* OBJ: düğüm ızgarası z[i][j] (x=Doğu i yönü, j=Kuzey), y-yukarı: v x kot -kuzey. Kütle varsa kutu eklenir. */
PU.obj=function(z,x0,y0,cs,kutle,notlar){var o='',nx=z.length,ny=z[0].length,i,j,id=function(a,b){return a*ny+b+1;},nv=nx*ny;
  (notlar||[]).forEach(function(n){o+='# '+tr(n)+'\n';});o+='o arazi\n';
  for(i=0;i<nx;i++)for(j=0;j<ny;j++)o+='v '+(x0+i*cs).toFixed(3)+' '+z[i][j].toFixed(3)+' '+(-(y0+j*cs)).toFixed(3)+'\n';
  for(i=0;i<nx-1;i++)for(j=0;j<ny-1;j++){o+='f '+id(i,j)+' '+id(i+1,j)+' '+id(i+1,j+1)+'\n';o+='f '+id(i,j)+' '+id(i+1,j+1)+' '+id(i,j+1)+'\n';}
  if(kutle){o+='o kutle\n';kutle.taban.concat(kutle.tepe).forEach(function(p){o+='v '+p[0].toFixed(3)+' '+p[2].toFixed(3)+' '+(-p[1]).toFixed(3)+'\n';});
    var b=nv;o+='f '+(b+1)+' '+(b+2)+' '+(b+3)+' '+(b+4)+'\nf '+(b+5)+' '+(b+8)+' '+(b+7)+' '+(b+6)+'\n';
    for(i=0;i<4;i++){var q=(i+1)%4;o+='f '+(b+1+i)+' '+(b+1+q)+' '+(b+5+q)+' '+(b+5+i)+'\n';}}
  return o;};
PU.csv=function(rows,ondalik,notlar){var f=function(v,d){var s=v.toFixed(d);return ondalik===','?s.replace('.',','):s;},s='\ufeffNo;Tur;Boylam;Enlem;TM Dogu (m);TM Kuzey (m);Kot (m, yaklasik)\n';
  rows.forEach(function(r){s+=[r.ad,r.tur,f(r.lng,7),f(r.lat,7),f(r.e,2),f(r.n,2),r.z==null?'':f(r.z,2)].join(';')+'\n';});
  (notlar||[]).forEach(function(n){s+='"'+tr(n).replace(/"/g,'""')+'"\n';});return s;};
if(typeof module!=='undefined'&&module.exports)module.exports=PU;
root.DPX=PU;PU._tile=function(fn){fetchTileImpl=fn;dem=null;};
if(typeof document==='undefined'||typeof window==='undefined')return;

/* ═══ Tarayıcı bölümü ═══ */
var mp=null,X=null,WK=null,LOGS=[],dem=null,fetchTileImpl=null,DEMZ=14,DEMURL='https://s3.amazonaws.com/elevation-tiles-prod/terrarium/{z}/{x}/{y}.png';
function $(i){return document.getElementById(i);}
function esc(s){return String(s==null?'':s).replace(/[&<>"']/g,function(c){return {'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c];});}
function num(v){var n=parseFloat(String(v).replace(',','.'));return isFinite(n)?n:null;}
function f2(v,d){return v==null?'—':v.toFixed(d==null?2:d).replace('.',',');}
function say(m,bad){var e=$('dxS');if(e){e.textContent=m;e.style.color=bad?'#fca5a5':'#e2e8f0';}if(bad)console.error('[dp-3d-plus] '+m);}
function log(kind,msg,err){var l=new Date().toLocaleTimeString('tr-TR')+' '+kind+' · '+msg+(err&&err.message?' ['+err.message+']':'');LOGS.push(l);if(LOGS.length>80)LOGS.shift();
  (kind==='HATA'?console.error:kind==='UYARI'?console.warn:console.log)('[dp-3d-plus] '+msg,err||'');var t=$('dxLog');if(t)t.value=LOGS.join('\n');}
function fail(where,e){log('HATA',where+' başarısız',e);say(where+' başarısız: '+(e&&e.message||e)+' (ayrıntı için 🩺 Tanı)',1);}
function stopOrbit(){var b=$('d3O');if(b&&b.textContent.indexOf('açık')>-1)DP3D.toggleOrbit();}
/* DEM: dp-3d.js CFG.dem ile aynı kaynak/zoom. MapLibre'in queryTerrainElevation'ı kullanılmaz (4.7.1'de merkez kotuna göre + abartılı, karo yoksa 0). */
function fetchTile(z,x,y){if(fetchTileImpl)return fetchTileImpl(z,x,y);var n=Math.pow(2,z);if(y<0||y>=n)return Promise.reject(new Error('karo satırı dünya dışında'));x=((x%n)+n)%n;
  return fetch(DEMURL.replace('{z}',z).replace('{x}',x).replace('{y}',y),{mode:'cors'}).then(function(r){if(!r.ok)throw new Error('DEM karosu HTTP '+r.status+' ('+z+'/'+x+'/'+y+')');return r.blob();})
  .then(function(b){return createImageBitmap(b,{premultiplyAlpha:'none',colorSpaceConversion:'none'});})
  .then(function(bm){if(bm.width!==256||bm.height!==256)throw new Error('beklenmeyen karo boyutu '+bm.width+'×'+bm.height);var c=document.createElement('canvas');c.width=256;c.height=256;var g=c.getContext('2d',{willReadFrequently:true});g.drawImage(bm,0,0);return g.getImageData(0,0,256,256);});}
function demS(){if(!dem)dem=PU.demSampler(DEMZ,256,fetchTile);return dem;}
function elevMany(lls){return demS().getMany(lls).then(function(a){if(a.errors&&a.errors.length)log('HATA','DEM karosu alınamadı (ağ/CORS)',a.errors[0]);var nul=a.filter(function(v){return v==null;}).length;if(nul)log('UYARI',nul+'/'+a.length+' noktada DEM kotu alınamadı');return a;});}
function elevPeek(ll){return dem?dem.peek(ll[0],ll[1]):null;}
function exag(){var t=mp.getTerrain&&mp.getTerrain();return (t&&typeof t.exaggeration==='number')?t.exaggeration:1;}
function emp(){return {type:'FeatureCollection',features:[]};}
function setS(id,fc){var s=mp.getSource(id);if(s)s.setData(fc);}
function dl(name,text,mime){var a=document.createElement('a');a.href=URL.createObjectURL(new Blob([text],{type:mime||'text/plain;charset=utf-8'}));a.download=name;document.body.appendChild(a);a.click();a.remove();}
function ringOf(g){if(!g)return null;if(g.type==='Polygon')return g.coordinates[0];if(g.type==='MultiPolygon'){var b=null,ba=-1;g.coordinates.forEach(function(p){var a=PU.alan(p[0]);if(a>ba){ba=a;b=p[0];}});return b;}return null;}
function ll2xy(ll){return [(ll[0]-X.ref.lng0)*X.ref.kx,(ll[1]-X.ref.lat0)*X.ref.ky];}
function xy2ll(p){return PU.toLL(X.ref,p);}
function tmOf(ll){return PU.tm(ll[0],ll[1],X.dom,1,500000);}

var CSS='#dxP{position:absolute;right:8px;bottom:8px;z-index:4;width:min(370px,calc(100vw - 16px));max-height:68vh;overflow:auto;background:rgba(13,34,71,.95);color:#fff;border:1px solid #b8932a;border-radius:12px;padding:10px;font:600 12px Nunito,system-ui,sans-serif;display:none}'+
'#dxP h3{margin:0 0 6px;font-size:13px;color:#b8932a}#dxP .dxw{background:#7f1d1d;border-radius:8px;padding:6px 8px;font-size:11px;margin-bottom:6px}#dxP summary{cursor:pointer;color:#FBBF24;margin-top:6px}'+
'#dxP .g{display:grid;grid-template-columns:1fr 1fr;gap:6px}#dxP label{display:block;font-size:10px;color:#cbd5e1}#dxP input,#dxP select{width:100%;box-sizing:border-box;padding:5px;border-radius:6px;border:1px solid #475569;background:#0b1730;color:#fff;font:600 12px Nunito,system-ui,sans-serif}'+
'#dxP .b{border:0;border-radius:14px;padding:7px 11px;background:#b8932a;color:#0d2247;font:800 11px Nunito,sans-serif;margin:6px 4px 0 0}#dxP canvas{width:100%;background:#0b1730;border-radius:6px;margin-top:6px}'+
'#dxP table{width:100%;border-collapse:collapse;font-size:10.5px;margin-top:6px}#dxP td,#dxP th{border:1px solid #334155;padding:2px 4px;text-align:right}#dxP th{background:#1e293b}#dxP td:first-child{text-align:left}'+
'#dxS{margin-top:6px;font-size:11px}#dxL span{display:inline-block;margin:2px 6px 0 0;font-size:10px}#dxL i{display:inline-block;width:10px;height:10px;margin-right:3px;vertical-align:middle}'+
'#dxW{position:absolute;left:0;right:0;bottom:0;z-index:6;background:rgba(13,34,71,.9);color:#fff;font:600 12px Nunito,system-ui,sans-serif;padding:8px 10px;display:none}#dxW .pad{position:absolute;right:10px;bottom:70px;display:grid;grid-template-columns:repeat(3,44px);gap:4px}#dxW .pad button{height:44px;border-radius:10px;border:1px solid #b8932a;background:rgba(13,34,71,.8);color:#fff;font-size:16px;touch-action:none}';

function panel(){var d=document.createElement('div');d.id='dxP';
  d.innerHTML='<style>'+CSS+'</style><h3>📐 Vaziyet · Eğim · Kot</h3><div class="dxw">'+esc(DISC)+'</div>'+
  '<details open><summary>🏗 Kütle (vaziyet)</summary><div class="g"><label>En (m)<input id="dxW0" value="10" inputmode="decimal"></label><label>Boy (m)<input id="dxL0" value="12" inputmode="decimal"></label>'+
  '<label>Kat sayısı<input id="dxN" value="2" inputmode="numeric"></label><label>Kat yüksekliği (m)<input id="dxH" value="3" inputmode="decimal"></label>'+
  '<label>Açı (°, kuzeyden saat yönünde — boy ekseni)<input id="dxA" value="0" inputmode="decimal"></label><label>Kaydırma adımı (m)<input id="dxSt" value="0.5" inputmode="decimal"></label></div>'+
  '<button class="b" id="dxC">Merkeze yerleştir</button><button class="b" id="dxP1">Haritaya tıkla</button><button class="b" id="dxM">Kütleyi kaldır</button>'+
  '<div><button class="b" data-n="-1,0">◀ en</button><button class="b" data-n="1,0">en ▶</button><button class="b" data-n="0,1">▲ boy</button><button class="b" data-n="0,-1">boy ▼</button></div>'+
  '<button class="b" id="dxB">🛰 Kuşbakışı / 3B</button><canvas id="dxV" width="340" height="230"></canvas><div class="dxn" id="dxVi"></div></details>'+
  '<details><summary>✂ Kesit profili</summary><label>Eksen<select id="dxAx"><option value="pl">Parsel uzun ekseni</option><option value="ps">Parsel kısa ekseni</option><option value="kl">Kütle boy ekseni</option><option value="ke">Kütle en ekseni</option><option value="o">Özel açı</option></select></label>'+
  '<label>Özel açı (°)<input id="dxAo" value="0" inputmode="decimal"></label><button class="b" id="dxK">Kesit çiz</button><canvas id="dxKc" width="340" height="170"></canvas><div id="dxKi"></div></details>'+
  '<details><summary>⛰ Eğim analizi / haritası</summary><button class="b" id="dxE">Eğimi hesapla</button><button class="b" id="dxEt">Haritayı aç/kapat</button><div id="dxEi"></div><div id="dxL"></div></details>'+
  '<details><summary>📋 Köşe kotları</summary><button class="b" id="dxT">Kotları oku</button><label>CSV ondalık<select id="dxO"><option value=",">virgül (Excel-TR)</option><option value=".">nokta (genel)</option></select></label><button class="b" id="dxCsv">CSV indir</button><div id="dxTb"></div></details>'+
  '<details><summary>💾 CAD / 3B dışa aktarım</summary><label>Koordinat sistemi<select id="dxF"><option value="tm">TUREF TM (gerçek koordinat)</option><option value="yerel">Yerel (parsel merkezi 0,0)</option></select></label>'+
  '<button class="b" id="dxD">DXF indir</button><button class="b" id="dxJ">OBJ indir</button><div class="dxn">DXF R12 ASCII üretilir; binary .dwg yazılmaz. OBJ: y-yukarı, metre.</div></details>'+
  '<details><summary>🩺 Tanı (sorun olursa kopyalayıp gönderin)</summary><textarea id="dxLog" rows="6" readonly style="width:100%;box-sizing:border-box;background:#0b1730;color:#e2e8f0;border:1px solid #475569;border-radius:6px;font:10px monospace"></textarea><button class="b" id="dxLc">Kopyala</button><button class="b" id="dxLx">Temizle</button></details>'+
  '<button class="b" id="dxG" style="margin-top:8px">🚶 Projede Gez</button><div id="dxS"></div><div style="font-size:10px;color:#fbbf24;margin-top:6px">'+esc(DISC)+'</div>';
  return d;}

/* ── Kütle ── */
function massRead(){var w=num($('dxW0').value),l=num($('dxL0').value),n=num($('dxN').value),h=num($('dxH').value),a=num($('dxA').value);
  if(w==null||l==null||w<=0||l<=0){say('En ve boy pozitif sayı olmalı.',1);return null;}if(n==null||n<1||h==null||h<=0){say('Kat sayısı ≥1 ve kat yüksekliği >0 olmalı.',1);return null;}
  return {w:w,l:l,n:Math.round(n),h:h,th:a==null?0:a};}
function massDraw(){var m=X.mass;if(!m){setS('dxMass',emp());setS('dxMassL',emp());vaz();return;}
  var M=PU.kutle(m.c,m.w,m.l,m.th),ll=M.map(xy2ll);ll.push(ll[0]);X.M=M;
  setS('dxMass',{type:'FeatureCollection',features:[{type:'Feature',properties:{h:m.n*m.h},geometry:{type:'Polygon',coordinates:[ll]}}]});
  setS('dxMassL',{type:'Feature',properties:{},geometry:{type:'LineString',coordinates:ll}});
  var ok=PU.parseldeMi(X.xy,M);$('dxVi').textContent='Kütle '+f2(m.w,1)+'×'+f2(m.l,1)+' m · '+m.n+' kat · '+f2(m.n*m.h,1)+' m'+(ok?'':' — ⚠ kütle parsel sınırının dışına taşıyor');$('dxVi').style.color=ok?'#e2e8f0':'#fca5a5';vaz();}
function massSet(c){var p=massRead();if(!p)return;X.mass={c:c,w:p.w,l:p.l,n:p.n,h:p.h,th:p.th};massDraw();}
function massReparam(){if(!X.mass)return;var p=massRead();if(!p)return;X.mass={c:X.mass.c,w:p.w,l:p.l,n:p.n,h:p.h,th:p.th};massDraw();}
function vaz(){var c=$('dxV'),g=c.getContext('2d'),W=c.width,H=c.height,xs=X.xy.map(function(p){return p[0];}),ys=X.xy.map(function(p){return p[1];}),
  x0=Math.min.apply(null,xs),x1=Math.max.apply(null,xs),y0=Math.min.apply(null,ys),y1=Math.max.apply(null,ys),sc=Math.min((W-40)/(x1-x0||1),(H-40)/(y1-y0||1)),
  P=function(p){return [20+(p[0]-x0)*sc+((W-40)-(x1-x0)*sc)/2,H-20-(p[1]-y0)*sc-((H-40)-(y1-y0)*sc)/2];};
  g.clearRect(0,0,W,H);g.fillStyle='#0b1730';g.fillRect(0,0,W,H);g.beginPath();X.xy.forEach(function(p,i){var q=P(p);i?g.lineTo(q[0],q[1]):g.moveTo(q[0],q[1]);});g.closePath();g.fillStyle='rgba(16,185,129,.25)';g.fill();g.strokeStyle='#A7F3D0';g.lineWidth=2;g.stroke();
  g.fillStyle='#fff';g.font='11px sans-serif';X.xy.forEach(function(p,i){var q=P(p);g.fillText('K'+(i+1),q[0]+4,q[1]-4);});
  if(X.M){g.beginPath();X.M.forEach(function(p,i){var q=P(p);i?g.lineTo(q[0],q[1]):g.moveTo(q[0],q[1]);});g.closePath();g.fillStyle='rgba(245,158,11,.55)';g.fill();g.strokeStyle='#F59E0B';g.stroke();X.M.forEach(function(p,i){var q=P(p);g.fillText('M'+(i+1),q[0]+3,q[1]+11);});}
  g.fillStyle='#b8932a';g.fillText('K ↑',W-34,16);var L=Math.pow(10,Math.floor(Math.log10(40/sc))),bw=L*sc;g.fillStyle='#fff';g.fillRect(14,H-12,bw,3);g.fillText(L+' m',14,H-16);}

/* ── Kesit ── */
function kBr(){var v=$('dxAx').value,c;if(v==='kl'||v==='ke'){if(!X.mass){say('Kütle eksenleri için önce kütle yerleştirin.',1);return null;}return v==='kl'?X.mass.th:X.mass.th+90;}
  if(v==='o'){var ao=num($('dxAo').value);if(ao==null){say('Özel açı sayı olmalı.',1);return null;}return ao;}
  var b=0,bl=-1,i,a,q,dx,dy,l;for(i=0;i<X.xy.length;i++){a=X.xy[i];q=X.xy[(i+1)%X.xy.length];dx=q[0]-a[0];dy=q[1]-a[1];l=Math.sqrt(dx*dx+dy*dy);if(l>bl){bl=l;b=Math.atan2(dx,dy)/K;}}
  return v==='pl'?b:b+90;}
function kesit(){var br=kBr();if(br==null)return;var ax=$('dxAx').value,c=(ax==='kl'||ax==='ke')&&X.mass?X.mass.c:PU.merkez(X.xy),d=[Math.sin(br*K),Math.cos(br*K)],
  ts=X.xy.map(function(p){return (p[0]-c[0])*d[0]+(p[1]-c[1])*d[1];}),t0=Math.min.apply(null,ts),t1=Math.max.apply(null,ts),mg=(t1-t0)*.1;t0-=mg;t1+=mg;
  var N=60,pts=[],i,t;for(i=0;i<=N;i++){t=t0+(t1-t0)*i/N;pts.push({t:t,z:null,ll:xy2ll([c[0]+t*d[0],c[1]+t*d[1]])});}
  say('DEM karoları okunuyor…');
  elevMany(pts.map(function(q){return q.ll;})).then(function(zs){zs.forEach(function(v,k){pts[k].z=v;});var nul=zs.filter(function(v){return v==null;}).length;
    setS('dxKes',{type:'Feature',properties:{},geometry:{type:'LineString',coordinates:[pts[0].ll,pts[N].ll]}});
    if(nul===pts.length){say('Veri bulunamadı: kesit hattında DEM kotu alınamadı.',1);X.kes=null;return;}
    var vs=zs.filter(function(v){return v!=null;}),zmin=Math.min.apply(null,vs),zmax=Math.max.apply(null,vs);
    X.kes={br:br,c:c,pts:pts,zmin:zmin,zmax:zmax,par:PU.kesisim(X.xy,c,br),kut:X.M?PU.kesisim(X.M,c,br):[]};kesitDraw();
    $('dxKi').innerHTML='Eksen '+f2(((br%360)+360)%360,1)+'° · uzunluk '+f2(t1-t0,1)+' m · kot '+f2(zmin)+'–'+f2(zmax)+' m (Δ '+f2(zmax-zmin)+' m)'+(nul?' · ⚠ '+nul+' noktada kot alınamadı':'')+'<br><span style="color:#fbbf24">DEM çözünürlüğü kaba; parsel içi kot farkı gerçeği yansıtmayabilir.</span>';say('');}).catch(function(e){fail('Kesit',e);});}
function kesitDraw(){var k=X.kes,c=$('dxKc'),g=c.getContext('2d'),W=c.width,H=c.height,pl=40,pr=10,pt=14,pb=26,t0=k.pts[0].t,t1=k.pts[k.pts.length-1].t,zl=k.zmin-1,zh=k.zmax+1,
  sx=function(t){return pl+(t-t0)/(t1-t0)*(W-pl-pr);},sy=function(z){return H-pb-(z-zl)/(zh-zl)*(H-pt-pb);};
  g.clearRect(0,0,W,H);g.fillStyle='#0b1730';g.fillRect(0,0,W,H);
  if(k.par.length>=2){g.fillStyle='rgba(16,185,129,.18)';g.fillRect(sx(k.par[0]),pt,sx(k.par[k.par.length-1])-sx(k.par[0]),H-pt-pb);}
  if(k.kut.length>=2){g.fillStyle='rgba(245,158,11,.35)';g.fillRect(sx(k.kut[0]),pt,sx(k.kut[k.kut.length-1])-sx(k.kut[0]),H-pt-pb);}
  g.strokeStyle='#FBBF24';g.lineWidth=2;g.beginPath();var pen=false;k.pts.forEach(function(q){if(q.z==null){pen=false;return;}var x=sx(q.t),y=sy(q.z);pen?g.lineTo(x,y):g.moveTo(x,y);pen=true;});g.stroke();
  g.fillStyle='#fff';g.font='10px sans-serif';g.fillText(f2(zh-1+1,1),2,pt+4);g.fillText(f2(zl,1),2,H-pb);g.fillText('mesafe (m)',W/2-24,H-6);g.fillStyle='#A7F3D0';g.fillText('parsel',pl+4,pt+10);if(k.kut.length>=2){g.fillStyle='#F59E0B';g.fillText('kütle',sx(k.kut[0])+3,pt+22);}
  g.fillStyle='#fbbf24';g.fillText('Yaklaşık kot (DEM) — ölçülü değil',pl+4,H-pb-4);}

/* ── Eğim ── */
function egim(){var xs=X.xy.map(function(p){return p[0];}),ys=X.xy.map(function(p){return p[1];}),x0=Math.min.apply(null,xs),x1=Math.max.apply(null,xs),y0=Math.min.apply(null,ys),y1=Math.max.apply(null,ys),
  cs=Math.max(2,Math.min(10,Math.max(x1-x0,y1-y0)/16)),nx=Math.ceil((x1-x0)/cs)+2,ny=Math.ceil((y1-y0)/cs)+2,gx=x0-cs/2,gy=y0-cs/2,lls=[],i,j;
  for(i=0;i<nx;i++)for(j=0;j<ny;j++)lls.push(xy2ll([gx+i*cs,gy+j*cs]));say('DEM karoları okunuyor…');
  elevMany(lls).then(function(flat){var z=[],nul=0,n=0;for(i=0;i<nx;i++){z.push([]);for(j=0;j<ny;j++){var v=flat[n++];if(v==null)nul++;z[i].push(v);}}
    var E=PU.egim(z,cs),fs=[],sum=0,cnt=0,mx=0,cls=[0,0,0,0,0];
    for(i=0;i<E.length;i++)for(j=0;j<E[i].length;j++){var e=E[i][j];if(e==null)continue;var cx=gx+(i+.5)*cs,cy=gy+(j+.5)*cs;if(!pip(X.xy,cx,cy))continue;
      var k=PU.sinif(e);cls[k]++;sum+=e;cnt++;if(e>mx)mx=e;
      fs.push({type:'Feature',properties:{c:PU.SINIF[k][1]},geometry:{type:'Polygon',coordinates:[[xy2ll([gx+i*cs,gy+j*cs]),xy2ll([gx+(i+1)*cs,gy+j*cs]),xy2ll([gx+(i+1)*cs,gy+(j+1)*cs]),xy2ll([gx+i*cs,gy+(j+1)*cs]),xy2ll([gx+i*cs,gy+j*cs])]]}});}
    if(!cnt){say('Eğim hesaplanamadı: parsel içinde yeterli DEM kotu yok ('+nul+' düğüm boş).',1);setS('dxSlope',emp());$('dxEi').textContent='';return;}
    setS('dxSlope',{type:'FeatureCollection',features:fs});if(mp.getLayer('dxSlope'))mp.setLayoutProperty('dxSlope','visibility','visible');X.egimSon={avg:sum/cnt,max:mx};
    $('dxEi').innerHTML='Ortalama eğim <b>%'+f2(sum/cnt,1)+'</b> · maksimum <b>%'+f2(mx,1)+'</b> ('+cnt+' hücre, '+f2(cs,1)+' m)'+(nul?' · ⚠ '+nul+' düğümde kot yok':'')+'<br><span style="color:#fbbf24">DEM kaba çözünürlüklü; eğim ön çalışma niteliğindedir, ölçülü topoğrafya yerine geçmez.</span>';
    $('dxL').innerHTML=PU.SINIF.map(function(s,k){return '<span><i style="background:'+s[1]+'"></i>'+s[2]+' · %'+Math.round(cls[k]/cnt*100)+'</span>';}).join('');say('');}).catch(function(e){fail('Eğim',e);});}

/* ── Köşe kotları ── */
function kotlar(){say('DEM karoları okunuyor…');var base=[];X.ll.forEach(function(q,i){var t=tmOf(q);base.push({ad:'K'+(i+1),tur:'Parsel',lng:q[0],lat:q[1],e:t.e,n:t.n,xy:X.xy[i]});});
  if(X.M)X.M.forEach(function(p,i){var q=xy2ll(p),t=tmOf(q);base.push({ad:'M'+(i+1),tur:'Kütle',lng:q[0],lat:q[1],e:t.e,n:t.n,xy:p});});
  return elevMany(base.map(function(r){return [r.lng,r.lat];})).then(function(zs){base.forEach(function(r,i){r.z=zs[i];});X.rows=base;var nul=base.filter(function(r){return r.z==null;}).length;
    var h='<table><tr><th>No</th><th>Boylam</th><th>Enlem</th><th>TM D (m)</th><th>TM K (m)</th><th>Kot (m)</th></tr>';
    base.forEach(function(r){h+='<tr><td>'+r.ad+'</td><td>'+r.lng.toFixed(6)+'</td><td>'+r.lat.toFixed(6)+'</td><td>'+f2(r.e,2)+'</td><td>'+f2(r.n,2)+'</td><td>'+(r.z==null?'—':f2(r.z,2))+'</td></tr>';});
    $('dxTb').innerHTML=h+'</table><div style="color:#fbbf24;font-size:10px;margin-top:4px">Yaklaşık kot (mutlak, deniz seviyesinden) — ölçülü halihazır/aplikasyon kotu değildir.'+(nul?' ⚠ '+nul+' noktada kot alınamadı (Veri bulunamadı).':'')+'</div>';
    if(nul)say(nul+' noktada kot alınamadı; dışa aktarımlar bu noktaları uydurmaz.',1);else say('');return base;}).catch(function(e){fail('Köşe kotları',e);return null;});}
function notes(){return [DISC,'Kot kaynagi: MapLibre arazi katmani (AWS Terrarium DEM). Koordinat: '+($('dxF').value==='tm'?'TUREF TM, DOM='+X.dom+', k0=1, FE=500000':'yerel (parsel merkezi 0,0)')+'.','Uretim: Parseldrone dp-3d-plus (tarayici) - '+new Date().toLocaleString('tr-TR')];}
function needK(){return kotlar().then(function(r){if(!r)return null;if(r.some(function(q){return q.z==null;})){say('Veri bulunamadı: bazı köşelerde kot yok; dışa aktarım yapılmadı (kot uydurulmaz).',1);return null;}return r;});}
function frame(r){return $('dxF').value==='tm'?{x:r.e,y:r.n}:{x:r.xy[0],y:r.xy[1]};}
function massZ(rows){var Mz=rows.filter(function(r){return r.tur==='Kütle';});if(!Mz.length||!X.mass)return null;var top=Math.max.apply(null,Mz.map(function(r){return r.z;}))+X.mass.n*X.mass.h;
  return {taban:Mz.map(function(r){var p=frame(r);return [p.x,p.y,r.z];}),tepe:Mz.map(function(r){var p=frame(r);return [p.x,p.y,top];})};}
function dxf(){needK().then(function(rows){if(!rows)return;var P=rows.filter(function(r){return r.tur==='Parsel';}),pp=P.map(function(r){var q=frame(r);return [q.x,q.y,r.z];}),xs=pp.map(function(p){return p[0];}),ys=pp.map(function(p){return p[1];}),
    th=Math.max(Math.max.apply(null,xs)-Math.min.apply(null,xs),Math.max.apply(null,ys)-Math.min.apply(null,ys))/60||1,k=null;
  if(X.kes){var zm=X.kes.zmin,bx=Math.max.apply(null,xs)+40,by=Math.min.apply(null,ys);k={pts:X.kes.pts.filter(function(q){return q.z!=null;}).map(function(q){return [bx+(q.t-X.kes.pts[0].t),by+(q.z-zm)];}),etiket:'KESIT PROFILI (x: mesafe m, y: kot farki; en dusuk kot = '+zm.toFixed(2)+' m, yaklasik DEM)'};}
  var out=PU.dxf({notlar:notes(),parsel:pp,noktalar:rows.map(function(r){var q=frame(r);return {ad:r.ad,x:q.x,y:q.y,z:r.z};}),kutle:massZ(rows),kesit:k,yukseklikMetin:th,notYeri:[Math.min.apply(null,xs),Math.min.apply(null,ys)-th*8,0]});
  dl('parsel-vaziyet.dxf',out,'application/dxf');say('DXF (R12, ASCII) indirildi. Kotlar yaklaşık DEM değeridir.');});}
function obj(){var xs=X.xy.map(function(p){return p[0];}),ys=X.xy.map(function(p){return p[1];}),mg=Math.max(20,.3*Math.max(Math.max.apply(null,xs)-Math.min.apply(null,xs),Math.max.apply(null,ys)-Math.min.apply(null,ys))),
  x0=Math.min.apply(null,xs)-mg,x1=Math.max.apply(null,xs)+mg,y0=Math.min.apply(null,ys)-mg,y1=Math.max.apply(null,ys)+mg,cs=Math.max(3,Math.min(10,Math.max(x1-x0,y1-y0)/40)),nx=Math.ceil((x1-x0)/cs)+1,ny=Math.ceil((y1-y0)/cs)+1,lls=[],i,j;
  for(i=0;i<nx;i++)for(j=0;j<ny;j++)lls.push(xy2ll([x0+i*cs,y0+j*cs]));say('Arazi ızgarası okunuyor…');
  elevMany(lls).then(function(flat){var z=[],nul=0,n=0;for(i=0;i<nx;i++){z.push([]);for(j=0;j<ny;j++){var v=flat[n++];if(v==null)nul++;z[i].push(v);}}
    if(nul){say('Veri bulunamadı: '+nul+' arazi düğümünde kot yok; OBJ üretilmedi (kot uydurulmaz).',1);return null;}return kotlar().then(function(r){return r?{z:z,r:r}:null;});})
  .then(function(o){if(!o)return;var km=null;if(X.mass&&o.r){var Mz=o.r.filter(function(q){return q.tur==='Kütle';});if(Mz.length&&Mz.every(function(q){return q.z!=null;})){var top=Math.max.apply(null,Mz.map(function(q){return q.z;}))+X.mass.n*X.mass.h;
      km={taban:Mz.map(function(q){return [q.xy[0],q.xy[1],q.z];}),tepe:Mz.map(function(q){return [q.xy[0],q.xy[1],top];})};}}
    var n=notes();n[1]=n[1].replace(/Koordinat:.*$/,'Koordinat: yerel metre, parsel merkezi (0,0); x=Dogu, z=-Kuzey, y=kot (OBJ y-yukari).');
    dl('parsel-arazi.obj',PU.obj(o.z,x0,y0,cs,km,n),'text/plain');say('OBJ indirildi ('+nx+'×'+ny+' düğüm, '+f2(cs,1)+' m aralık). Kotlar yaklaşık DEM değeridir.');}).catch(function(e){fail('OBJ',e);});}

/* ── Modül E: Projede Gez (göz hizası). Serbest kamera API'si varsa onu, yoksa/başarısızsa jumpTo(zoom 22, pitch≈85) yedeğini kullanır. ── */
var DISC_W='Yaklaşık kot (DEM) — ölçülü değil; ön çalışma, resmî belge yerine geçmez.',EYE=1.7;
function hud(){var h=$('dxW');if(h)return h;h=document.createElement('div');h.id='dxW';
  h.innerHTML='<style>'+CSS+'</style><b>🚶 Projede Gez</b> · W/↑ ileri · S/↓ geri · A/← sola · D/→ sağa · fare/parmak sürükle: bakış · Shift: hızlı · Esc: çık<br><span id="dxWk"></span><br><span style="color:#fbbf24;font-size:10px">'+esc(DISC_W)+'</span> '+
  '<button class="b" id="dxWx">✕ 3B Gezintiden Çık</button><div class="pad"><span></span><button data-k="bf">▲</button><span></span><button data-k="bl">◀</button><button data-k="bb">▼</button><button data-k="br">▶</button></div>';
  $('dp3d').appendChild(h);return h;}
function hudMsg(t,bad){var w=$('dxWk');if(w){w.textContent=t;w.style.color=bad?'#fca5a5':'#e2e8f0';}}
function walk(){if(WK)return;stopOrbit();say('Arazi kotu okunuyor…');var c0=X.mass?X.mass.c:PU.merkez(X.xy),st=xy2ll(c0),near=[st];
  [[-1,0],[1,0],[0,-1],[0,1]].forEach(function(d){near.push(xy2ll([c0[0]+d[0]*400,c0[1]+d[1]*400]));});
  elevMany(near).then(function(zs){if(zs[0]==null){say('Veri bulunamadı: DEM kotu alınamadığı için gezinti başlatılmadı (🩺 Tanı).',1);return;}
    say('');var h=hud();h.style.display='block';$('dxP').style.display='none';
    WK={ll:st,yaw:mp.getBearing(),pitch:82,z:null,keys:{},t:performance.now(),sv:{c:mp.getCenter(),z:mp.getZoom(),b:mp.getBearing(),p:mp.getPitch()},drag:null,mode:(typeof mp.getFreeCameraOptions==='function'&&typeof mp.setFreeCameraOptions==='function')?'free':'jump',fetching:false,err:0};
    log('BİLGİ','Gezinti başladı · kamera modu: '+(WK.mode==='free'?'serbest kamera':'jumpTo yedeği')+' · başlangıç kotu '+f2(zs[0])+' m · abartı ×'+exag());
    ['dragPan','scrollZoom','dragRotate','keyboard','doubleClickZoom','touchZoomRotate','touchPitch','boxZoom'].forEach(function(k){try{mp[k].disable();}catch(e){console.warn('[dp-3d-plus] '+k+' devre dışı bırakılamadı (bu MapLibre sürümünde olmayabilir)',e);}});
    WK.kd=function(e){if(/^(Key[WASD]|Arrow(Up|Down|Left|Right)|Shift(Left|Right))$/.test(e.code)){WK.keys[e.code]=1;e.preventDefault();}if(e.code==='Escape')walkStop();};
    WK.ku=function(e){delete WK.keys[e.code];};
    document.addEventListener('keydown',WK.kd);document.addEventListener('keyup',WK.ku);
    var cc=mp.getCanvasContainer();
    WK.pd=function(e){if(e.target.closest&&e.target.closest('#dxW'))return;WK.drag={x:e.clientX,y:e.clientY};};
    WK.pm=function(e){if(!WK||!WK.drag)return;WK.yaw+=(e.clientX-WK.drag.x)*.25;WK.pitch=Math.max(50,Math.min(85,WK.pitch-(e.clientY-WK.drag.y)*.25));WK.drag={x:e.clientX,y:e.clientY};};
    WK.pu=function(){if(WK)WK.drag=null;};
    cc.addEventListener('pointerdown',WK.pd);window.addEventListener('pointermove',WK.pm);window.addEventListener('pointerup',WK.pu);
    $('dxWx').onclick=function(){walkStop();};
    h.querySelectorAll('.pad button').forEach(function(b){var k=b.getAttribute('data-k');b.onpointerdown=function(e){e.stopPropagation();WK.keys[k]=1;};b.onpointerup=b.onpointerleave=function(){if(WK)delete WK.keys[k];};});
    walkLoop();}).catch(function(e){fail('Gezinti',e);walkStop(true);});}
function camSet(gz){
  if(WK.mode==='free'){try{var fc=mp.getFreeCameraOptions();fc.position=maplibregl.MercatorCoordinate.fromLngLat(WK.ll,gz*exag()+EYE);fc.setPitchBearing(WK.pitch,WK.yaw);mp.setFreeCameraOptions(fc);return;}
    catch(e){log('HATA','Serbest kamera başarısız; jumpTo yedeğine geçildi',e);WK.mode='jump';}}
  /* yedek: zoom 22'de kamera merkezden ~dist m geride; pitch göz hizasına (≈EYE) göre seçilir */
  var Hpx=mp.getContainer().clientHeight||800,mpp=40075016.686*Math.cos(WK.ll[1]*K)/(512*Math.pow(2,22)),dist=1.5*Hpx*mpp,p=Math.max(60,Math.min(85,Math.acos(Math.min(1,EYE/dist))/K)),off=dist*Math.sin(p*K),y=WK.yaw*K,
    c=[WK.ll[0]+Math.sin(y)*off/(R*Math.cos(WK.ll[1]*K)*K),WK.ll[1]+Math.cos(y)*off/(R*K)];
  mp.jumpTo({center:c,zoom:Math.min(22,mp.getMaxZoom()),pitch:p,bearing:WK.yaw});}
function walkLoop(){if(!WK)return;if(!$('dp3d')){walkStop(true);return;}
  try{var now=performance.now(),dt=Math.min(.1,(now-WK.t)/1000),k=WK.keys,fw=((k.KeyW||k.ArrowUp||k.bf)?1:0)-((k.KeyS||k.ArrowDown||k.bb)?1:0),sd=((k.KeyD||k.ArrowRight||k.br)?1:0)-((k.KeyA||k.ArrowLeft||k.bl)?1:0),sp=3*((k.ShiftLeft||k.ShiftRight)?2.5:1);WK.t=now;
    if(fw||sd){var y=WK.yaw*K,dE=(Math.sin(y)*fw+Math.cos(y)*sd)*sp*dt,dN=(Math.cos(y)*fw-Math.sin(y)*sd)*sp*dt;WK.ll=[WK.ll[0]+dE/(R*Math.cos(WK.ll[1]*K)*K),WK.ll[1]+dN/(R*K)];}
    var gz=elevPeek(WK.ll);
    if(gz==null){if(!WK.fetching){WK.fetching=true;elevMany([WK.ll]).then(function(){if(WK)WK.fetching=false;});}hudMsg('⚠ DEM karosu yükleniyor / alınamadı (son bilinen yükseklikte kalındı)',1);}
    else{WK.z=WK.z==null?gz:WK.z+(gz-WK.z)*Math.min(1,dt*8);hudMsg('Kamera: '+(WK.mode==='free'?'serbest':'yedek')+' · yaklaşık zemin kotu '+f2(WK.z)+' m (deniz seviyesinden) · göz +1,70 m · '+WK.ll[1].toFixed(5)+', '+WK.ll[0].toFixed(5));}
    if(WK.z!=null)camSet(WK.z);
    WK.raf=requestAnimationFrame(walkLoop);}
  catch(e){log('HATA','Gezinti döngüsü hatası; gezinti durduruldu',e);hudMsg('⚠ Gezinti hatası: '+(e&&e.message||e)+' (🩺 Tanı)',1);var w=WK;WK=null;if(w)walkTeardown(w,true);}}
function walkTeardown(w,quiet){cancelAnimationFrame(w.raf);document.removeEventListener('keydown',w.kd);document.removeEventListener('keyup',w.ku);
  try{mp.getCanvasContainer().removeEventListener('pointerdown',w.pd);}catch(e){console.warn('[dp-3d-plus] pointerdown dinleyicisi kaldırılamadı',e);}window.removeEventListener('pointermove',w.pm);window.removeEventListener('pointerup',w.pu);
  ['dragPan','scrollZoom','dragRotate','keyboard','doubleClickZoom','touchZoomRotate','touchPitch','boxZoom'].forEach(function(k){try{mp[k].enable();}catch(e){console.warn('[dp-3d-plus] '+k+' yeniden etkinleştirilemedi',e);}});
  if(!quiet&&mp){try{mp.jumpTo({center:w.sv.c,zoom:w.sv.z,bearing:w.sv.b,pitch:w.sv.p});}catch(e){log('HATA','Kamera geri yüklenemedi',e);}}}
function walkStop(quiet){if(!WK)return;var w=WK;WK=null;walkTeardown(w,quiet);var h=$('dxW');if(h)h.style.display='none';}

/* ── Başlatma ── */
function init(m){mp=m;var p=window.DP&&DP.cur&&DP.cur();if(!p||$('dxP'))return;var rg=ringOf(p.feature&&p.feature.geometry);
  if(!rg){console.error('[dp-3d-plus] parsel geometrisi okunamadı');return;}
  var pr=PU.project(rg);X={ref:pr,ll:pr.ll,xy:pr.xy,dom:PU.domOf(pr.lng0),mass:null,M:null,kes:null,rows:null,top:false};
  var d=panel();$('dp3d').appendChild(d);
  var bar=$('d3Bar'),b=document.createElement('button');b.className='d3b';b.id='dxBtn';b.textContent='📐 Vaziyet/Kot';
  b.onclick=function(){d.style.display=d.style.display==='block'?'none':'block';};if(bar)bar.appendChild(b);else{b.style.cssText='position:absolute;left:8px;top:8px;z-index:4';$('dp3d').appendChild(b);}
  mp.addSource('dxSlope',{type:'geojson',data:emp()});mp.addSource('dxMass',{type:'geojson',data:emp()});mp.addSource('dxMassL',{type:'geojson',data:emp()});mp.addSource('dxKes',{type:'geojson',data:emp()});
  mp.addLayer({id:'dxSlope',type:'fill',source:'dxSlope',paint:{'fill-color':['get','c'],'fill-opacity':.6}},mp.getLayer('edge')?'edge':undefined);
  mp.addLayer({id:'dxMass',type:'fill-extrusion',source:'dxMass',paint:{'fill-extrusion-color':'#F59E0B','fill-extrusion-base':0,'fill-extrusion-height':['get','h'],'fill-extrusion-opacity':.85}});
  mp.addLayer({id:'dxMassL',type:'line',source:'dxMassL',paint:{'line-color':'#ffffff','line-width':2}});
  mp.addLayer({id:'dxKes',type:'line',source:'dxKes',paint:{'line-color':'#ef4444','line-width':3,'line-dasharray':[2,2]}});
  ['dxW0','dxL0','dxN','dxH','dxA'].forEach(function(i){$(i).onchange=massReparam;});
  $('dxC').onclick=function(){massSet(PU.merkez(X.xy));};
  $('dxP1').onclick=function(){if(!massRead())return;say('Haritada kütlenin merkezini tıklayın…');mp.getCanvas().style.cursor='crosshair';
    mp.once('click',function(e){mp.getCanvas().style.cursor='';massSet(ll2xy([e.lngLat.lng,e.lngLat.lat]));say('');});};
  $('dxM').onclick=function(){X.mass=null;X.M=null;massDraw();$('dxVi').textContent='';};
  d.querySelectorAll('[data-n]').forEach(function(bt){bt.onclick=function(){if(!X.mass){say('Önce kütle yerleştirin.',1);return;}var a=bt.getAttribute('data-n').split(','),st=num($('dxSt').value)||.5,t=X.mass.th*K,
    wx=Math.cos(t),wy=-Math.sin(t),lx=Math.sin(t),ly=Math.cos(t);X.mass.c=[X.mass.c[0]+(+a[0])*st*wx+(+a[1])*st*lx,X.mass.c[1]+(+a[0])*st*wy+(+a[1])*st*ly];massDraw();};});
  $('dxB').onclick=function(){stopOrbit();if(!X.top){var lo=Math.min.apply(null,X.ll.map(function(q){return q[0];})),hi=Math.max.apply(null,X.ll.map(function(q){return q[0];})),la=Math.min.apply(null,X.ll.map(function(q){return q[1];})),lb=Math.max.apply(null,X.ll.map(function(q){return q[1];}));
    mp.fitBounds([[lo,la],[hi,lb]],{padding:70,pitch:0,bearing:0,maxZoom:20,duration:800});}else mp.easeTo({pitch:60,bearing:20,duration:800});X.top=!X.top;};
  $('dxK').onclick=kesit;$('dxE').onclick=egim;
  $('dxEt').onclick=function(){var on=mp.getLayoutProperty('dxSlope','visibility')==='none';mp.setLayoutProperty('dxSlope','visibility',on?'visible':'none');};
  $('dxT').onclick=kotlar;
  $('dxCsv').onclick=function(){needK().then(function(r){if(!r)return;dl('parsel-kose-kotlari.csv',PU.csv(r,$('dxO').value,notes()),'text/csv;charset=utf-8');say('CSV indirildi. Kotlar yaklaşık DEM değeridir.');});};
  $('dxD').onclick=dxf;$('dxJ').onclick=obj;$('dxG').onclick=walk;
  $('dxLc').onclick=function(){var t=$('dxLog');try{if(navigator.clipboard&&navigator.clipboard.writeText)navigator.clipboard.writeText(t.value).then(function(){say('Tanı kopyalandı.');},function(e){log('UYARI','Panoya yazılamadı; metni elle seçip kopyalayın',e);});else{t.select();document.execCommand('copy');say('Tanı kopyalandı.');}}catch(e){log('UYARI','Kopyalama başarısız; metni elle seçin',e);}};
  $('dxLx').onclick=function(){LOGS=[];$('dxLog').value='';};
  if(!window.__dpxHooks){window.__dpxHooks=1;window.addEventListener('error',function(e){log('HATA','JS hatası: '+e.message+' @'+String(e.filename||'').split('/').pop()+':'+e.lineno);});
    window.addEventListener('unhandledrejection',function(e){log('HATA','Yakalanmamış söz hatası',e.reason&&e.reason.message?e.reason:new Error(String(e.reason)));});}
  log('BİLGİ','dp-3d-plus v2 · maplibre '+(maplibregl.version||'?')+' · serbest kamera API: '+(typeof mp.getFreeCameraOptions==='function')+' · terrain: '+JSON.stringify(mp.getTerrain&&mp.getTerrain())+' · DEM: AWS Terrarium z'+DEMZ);
  vaz();}
if(root.DP3D&&DP3D.open&&DP3D.onReady){var o=DP3D.open;DP3D.open=function(){var r=o.apply(this,arguments);DP3D.onReady(init);return r;};}
})(typeof window!=='undefined'?window:globalThis);
