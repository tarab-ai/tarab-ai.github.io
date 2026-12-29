/* Typesets $...$ and $$...$$ with KaTeX, and wires the BibTeX Copy button. */
(function(){
if(window.renderMathInElement)renderMathInElement(document.body,{delimiters:[{left:'$$',right:'$$',display:true},{left:'$',right:'$',display:false}],ignoredTags:['script','noscript','style','textarea','pre','code'],throwOnError:false});
const b=document.getElementById('copy'),pre=document.getElementById('bib');
if(b&&pre)b.addEventListener('click',async()=>{try{await navigator.clipboard.writeText(pre.textContent);b.textContent='Copied'}catch(e){const r=document.createRange();r.selectNodeContents(pre);const s=getSelection();s.removeAllRanges();s.addRange(r);b.textContent='Selected: press Ctrl+C'}setTimeout(()=>{b.textContent='Copy'},2000)});
})();
