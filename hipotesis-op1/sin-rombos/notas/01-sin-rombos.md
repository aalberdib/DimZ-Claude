# Subretículos sin rombos en Af K y DosH (cierra el abierto 1 del Apéndice C)

## Resultado
- Reducción: si L es objeto de Af K o DosH K, todo subespacio conmensurable X ⊇ L es objeto del
  modelo. Arriba(L) es el mismo que en Lin K (mismo orden, ⊔ = suma, m = intersección, δ).
- Sobre toda cota L, de cualquier nivel, hay un rombo de altura 2: ningún Arriba(L) es distributivo.
- Caracterización (vale en todo retículo con valuación relativamente atómico): un subretículo de
  Arriba(L) no tiene rombos ⟺ D = 0 ⟺ es localmente coordenado (toda parte finita está en el
  subretículo coordenado C_L(P) de un conjunto independiente P de puntos sobre L).
- C_L(P) es isomorfo al retículo de partes de P, con δ = δL + |S|, y es maximal sin rombos en [L, J_L(P)].
- Ejemplo negativo: L0 = S_{-5} + <e0+e1> (nivel -4) en DosH y Af; puntos de nivel -3, techo -2.
- Sin axiomas nuevos: solo Ax4 y la existencia de puntos (propiedad de Lin K).

## Archivos
- latex/seccion-sin-rombos.tex: subsección para sec.distrib, después de «Dónde vale».
  Etiquetas nuevas: sec.sinrombos, R.D punto, R.P coordenado, R.D relatom, R.T sinrombos,
  R.T afin dosH, R.E sinrombos.
- latex/vista-previa-consolidado-con-seccion.pdf: el consolidado actual con la subsección insertada
  (compila sin errores ni referencias indefinidas; 83 p.).
- lean/: copia de lean_publico + biblioteca SinRombos (Puntos, Caracterizacion, Modelos) y
  SinRombosAxiomas.lean. Sin sorry; logs/axiomas-sinrombos.log (solo propext, Classical.choice,
  Quot.sound). lakefile.toml ya declara la biblioteca. Con poca memoria, compilar archivo por archivo.

## Para integrar en el consolidado 
1. Insertar latex/seccion-sin-rombos.tex al final de la subsección «Dónde vale» de sec.distrib.
2. Apéndice C: quitar el ítem 1 (queda cerrado por el Teorema R.T sinrombos y R.T afin dosH).
3. «Dónde vale», ítem «No vale»: puede remitir a R.T afin dosH (ningún Arriba(L) de Lin, Af, DosH
   es distributivo; sin rombos = localmente coordenados).
4. Tabla de modelos: la columna Distrib. de Af K y DosH K sigue en «no»; observación opcional
   «sin rombos = localmente coordenado».
5. Lean: agregar la carpeta SinRombos/, SinRombosAxiomas.lean, el lean_lib en lakefile.toml, la línea
   del LEEME y una fila en la tabla de correspondencia (Apéndice B).
