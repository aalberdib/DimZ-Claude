# Fondos ideales descritos sin modelo ambiente

Fecha: 2026-12-21. Origen: preguntas abiertas (Apéndice C del consolidado). Sin axiomas nuevos, todo nivel
de ℤ. No se tocó el consolidado, el paper oficial, dimz-inicio ni el Doc. Lean en `../lean` (35 resultados,
sin `sorry`, solo `propext`, `Classical.choice`, `Quot.sound`).

## 1. En todo modelo: un fondo es una familia de puntos
- p, q de nivel n+1 son **alineables sobre n** si hay un objeto de nivel ≤ n+2 encima de los dos.
  Equivale a μ(p,q) ≥ n (fórmula unificada). μ es monótona en los dos lugares.
- Si P es una familia de objetos de nivel n+1 alineables dos a dos, ↑P (lo que tiene debajo un punto de P)
  es un fondo de nivel n; sus puntos son los congruentes con los de P; es ideal sse ningún objeto está
  debajo de todo P.
- Todo fondo es ↑(sus puntos). Así, **fondo de nivel n = familia de objetos de nivel n+1 que, dos a dos,
  están debajo de un objeto de nivel n+2**. Solo usa u y δ.
- El fondo real de un objeto o (lo que está encima de o y sube) es un fondo real (formaliza el Ejemplo NE.E).

## 2. Fondo máximo y propiedad del triángulo
- No degenerado = tiene un triángulo (p ≇ q, r fuera de p↑q). Si todos los puntos están en una recta, es degenerado.
- T_n(p,q,r) = objetos de nivel n+1 alineables con p, q y r (solo u y δ).
- **Propiedad del triángulo**: los de T_n(p,q,r) son alineables entre sí. Si vale: todo fondo no degenerado F
  está en un único fondo máximo F̂ = ↑T_n(p,q,r), el mismo para cualquier triángulo de F (Lean, en abstracto).
- No se sabe si la propiedad se deduce del sistema mínimo. **No se propone como axioma**.

## 3. En toda la familia LinΩ (Klein, afín, DosH, Lin K, finitas)
- Estrella: tres subespacios de dim n+1 que se cortan dos a dos en dim ≥ n y no están en un mismo n+2
  contienen al mismo S de dim n; todo otro que corta a los tres en dim ≥ n también lo contiene.
- Por eso LinΩ tiene la propiedad del triángulo, y todo fondo no degenerado tiene un **subespacio oculto**
  S = p∩q (único, contenido en todo el fondo). El fondo es ideal sse S no es objeto (S∩Ω = ∅), y entonces
  F̂ = {W ⊇ S} = ↑T(p,q,r).
- Lin K: todo fondo no degenerado es real. Afín: ideal sse S ⊆ {f(0)=0} (fondos del infinito).
  Klein: F_a es no degenerado, dos puntos distintos se cortan justo en S_a, F_a = ↑T(p,q,r) y es máximo.

## 4. Contraejemplo: fondo ideal degenerado en Lin K
- H_j = S_j + W[j+1, n+2) (j ≤ n+1), hiperplanos de la recta S_{n+2}. Su fondo es ideal, sin ningún
  subespacio conmensurable debajo, y degenerado (todos los puntos en S_{n+2}). Todo nivel n.
- Consecuencias: la tabla del consolidado («Lin K: no hay fondos ideales») vale solo para no degenerados;
  la pregunta del Apéndice C («¿todo fondo ideal proviene de un subespacio oculto?») es **no** en general
  y **sí** (en LinΩ) para los no degenerados.

## 5. Otros modelos (en papel)
La prueba de la estrella solo usa un nivel estrictamente monótono y modular en un retículo ambiente con los
mismos supremos; vale igual en exponentes, ortantes y LibreP (viven en ℤ^(ℕ) coordenada a coordenada).

## 6. Entregables
- `latex/seccion-fondos-internos.tex` (rótulos FI), `latex/apendice-lean-filas.tex`, `latex/cambios-consolidado.md`,
  `latex/prueba-insertada.pdf` (copia del consolidado con la sección: 94 p., sin errores).
- Va en la Sección «Fondos ideales y geometrías no euclidianas», antes de «Resumen».

## 7. Opciones para seguir
1. Llevar al consolidado (lo integra su tarea).
2. Atacar la propiedad del triángulo en todo modelo: buscar prueba desde el sistema mínimo o un modelo donde falle.
3. Pausar aquí.

## 8. Propiedad del triángulo (2026-12-21)
- **Resultado (Lean, sin sorry, axiomas estándar):** todo modelo con **envolvente modular** tiene la propiedad
  del triángulo. Envolvente = retículo L con nivel modular estrictamente monótono y φ: 𝒞 → L que lee u, δ y ↑.
  Solo usa Ax2. Es una propiedad de modelos, no un axioma.
- Casos: **todo modelo sin paralelas** (el cociente 𝒞/≅ con ↑ y ↓ es su propia envolvente, por Ax2 y Ax4);
  toda LinΩ (dentro de Lin K); LibreP (dentro de ℤ^(ℕ)).
- No encontré un modelo donde falle: tendría que tener parejas sin m y no tener envolvente modular, así que no
  puede vivir dentro de Lin K ni de ℤ^(ℕ) con los mismos supremos.
- Pregunta que queda: ¿todo modelo del sistema mínimo tiene envolvente modular? (= ¿los ínfimos que faltan
  siempre pueden agregarse como objetos ocultos?).
- Entregables: `latex/seccion-triangulo.tex` (reemplaza la Obs. FI.O otros), `latex/apendice-lean-filas-triangulo.tex`,
  `latex/cambios-consolidado-triangulo.md`, `latex/prueba-insertada-triangulo.pdf` (95 p., sin errores);
  Lean `Envolvente.lean`, `SinParalelas.lean`.

## 9. Problema abierto 3: envolvente modular (2026-12-22)
Lean nuevo: `TrianguloReal.lean` (14 resultados; biblioteca: 60, solo axiomas estándar, sin sorry). Sistema mínimo,
todo modelo, todo nivel (también negativos), sin axiomas nuevos.

**Probado en Lean**
- Lema de dos rectas: dos rectas distintas con un objeto s de nivel n+1 debajo, que generan a lo sumo un plano y tienen
  debajo a I, tienen a I debajo de s (usa Ax4).
- **Estrella real**: si dos vértices p, q de un triángulo tienen cota inferior común, I = p⇩q (nivel n) está debajo de
  todo objeto alineable con los tres vértices; T(p,q,r) = puntos encima de I. ⇒ **la propiedad del triángulo vale para
  todo triángulo real, en todo modelo.**
- Todo fondo real no degenerado está en un único fondo máximo: el fondo real de p⇩q (un objeto del modelo).
- **Un fondo no degenerado es ideal ⟺ ningún par de puntos distintos tiene cota inferior común.** Sin paralelas ⇒ todo
  fondo no degenerado es real (generaliza el resultado de Lin K).
- **Dónde puede fallar**: si s, s' ∈ T(p,q,r) no son alineables, el triángulo es totalmente ideal, los cinco objetos están
  en el plano Π = (p⇧q)⇧r (nivel n+3), s⇧s' ≅ Π, y s, s' no son vértices ni tienen cota inferior común con ninguno.

**Sin cerrar (papel / conjetura)**
- Si la propiedad del triángulo vale para triángulos totalmente ideales. Si vale, todo fondo no degenerado de todo modelo
  tiene un único fondo máximo.
- Si todo modelo tiene envolvente modular (más fuerte).
- Contraejemplo: no encontrado. Debe tener parejas sin m, no tener envolvente modular y realizar la configuración de cinco
  objetos coplanares de arriba. Intentos en papel: pegar dos copias de un LinΩ a lo largo de una parte superior falla
  porque las parejas cruzadas pierden el supremo único (Ax2); dar a cada punto un mundo inferior propio falla por el Ax5
  (obliga a puntos «mixtos» en cada recta). Parece que el Ax5 mezcla lo suficiente como para forzar la estrella, pero no
  hay prueba.

Entregables: `latex/seccion-triangulo-real.tex`, `latex/abiertos-item-envolvente.tex`,
`latex/apendice-lean-filas-triangulo-real.tex`, `latex/cambios-consolidado-triangulo-real.md`,
`latex/prueba-insertada-triangulo-real.pdf` (110 p., sin errores).

## 10. Vuelta 4 (2026-12-22): caso totalmente ideal y teorema del haz

**Probado en Lean (PropiedadHaz.lean, sin sorry, axiomas estándar):**
- `PropHaz`: cuatro objetos p, q, s, s' de nivel n+1, p ≇ q, s y s' fuera de p⇧q, cinco pares
  alineables ⇒ s, s' alineables.
- `en_dos_rectas`: un objeto de nivel n+1 en dos rectas distintas de un vértice x es congruente con x.
- `haz_triangulo`: propiedad del haz ⇒ propiedad del triángulo (todo modelo).
- `haz_real`: la conclusión vale si p, q tienen cota inferior común (todo modelo).
- `EnvolventeModular.haz`, `haz_sin_paralelas`, `haz_omega`, `haz_libreP`: vale con envolvente modular.

**Literatura (citada, no formalizada):** Kantor 1974 (leído): hipótesis de retículo geométrico (rango
finito, atomístico, semimodular, con ínfimos); con condiciones sobre residuos hay inmersión modular; hay
contraejemplos (espacios de Witt, familia en todo rango ≥ 3). Kahn 1980: solo resumen (rango 4,
localmente plano proyectivo + teorema del haz ⇒ inmersión; planos inversivos/Miquel). No se aplican tal
cual: en el sistema no hay átomos (niveles sin piso) y faltan justo los ínfimos en cuestión. Ax5 no
reemplaza la hipótesis de átomos. Levantar a una ventana más alta (como Desargues) usa intersecciones de
planos que vuelven a ser ínfimos faltantes.

**Estado exacto:** abierto si la propiedad del haz (equivalentemente, la parte que falta de la del
triángulo) vale cuando ningún par de p, q, s, s' tiene cota inferior común. Un contraejemplo: modelo
del sistema mínimo, niveles en todo ℤ, sin envolvente modular, con cuatro objetos así. Candidatos (sin
verificar): geometrías localmente proyectivas no sumergibles (Kantor, Kahn) extendidas a ℤ niveles.
Intentos previos (pegar dos LinΩ, mundos inferiores propios) rompen Ax2 o Ax5.

Entrega: latex/seccion-haz.tex, abiertos-item-haz.tex, apendice-lean-filas-haz.tex,
cambios-consolidado-haz.md, prueba-insertada-haz.pdf (114 p.).

## 11. Vuelta 5 (2026-12-22): el problema 3 se cierra en negativo

Pista inicial (completación libre de Vámos × Lin ℚ) verificada y corregida.

**Probado en Lean (sin sorry, axiomas estándar):**
- `ProductoLocal`: si `G` es una geometría local graduada (`RedLocal`: semirretículo con rango, ínfimos
  con ley modular cuando hay cota común, μ monótono, estricto y con pares paralelos), `G × Q` con `Q`
  graduado modular es un orden graduado afín, así que cumple Ax1–Ax5 en todo nivel. Los pares sin cota
  común de `G` siguen sin ella.
- `Bloques`: toda geometría de bloques ((i) tres puntos en exactamente un bloque; (ii) dos bloques
  comparten 0 o 2 puntos; bloques de ≥3 puntos y distintos de todo) es `RedLocal`. Clave: agregar un punto
  de afuera sube el rango en uno.
- `Witt`: S(3,6,22) (77 hexadas, del código de Golay) cumple (i) y (ii) (cálculo `decide +kernel`).
  En W22 × Lin ℚ el haz falla en todo nivel con las rectas {0,1}, {2,5}, {3,21}, {4,9}; no hay envolvente
  modular. Hay pares ideales.
- `TrianguloFalla`: con cinco rectas disjuntas p,q,r,s,s' cuyas nueve uniones (todas salvo s∪s') están en
  bloques y r fuera del bloque de p∪q, la propiedad del triángulo falla en todo nivel.

**Papel:** la completación libre de la configuración de diez puntos (nueve bloques) da una geometría
de bloques con esa configuración (Proposición FI.P libre). Con la configuración de Vámos (8 puntos)
de la pista inicial solo falla el haz; para el triángulo hace falta r.
**Cálculo fuera de Lean:** en W22 la propiedad del triángulo vale para todo triángulo de rectas de una
capa (por eso no sirve para el triángulo).

**Sobre la pista:** se sostiene completa (sin vacío; (ii) es justo lo que pide Ax4 cuando dos planos se
cortan). El único cambio: con la configuración de Vámos falla el haz, pero para que falle el triángulo hace
falta una quinta recta r (configuración de diez puntos).

Entrega: latex/seccion-haz.tex (revisada), latex/seccion-sin-envolvente.tex,
apendice-lean-filas-sin-envolvente.tex, cambios-consolidado-sin-envolvente.md,
prueba-insertada-sin-envolvente.pdf (120 p.).

## 12. Vuelta 6 (2026-12-22, integrada el 2026-12-23): completación libre en Lean

`Completacion.lean` formaliza la completación libre (Proposición FI.P libre, ahora enunciada para toda
configuración inicial en que dos bloques comparten a lo sumo dos puntos) y `Diez.lean` la aplica a la
configuración de diez puntos: `Diez.triangulo_no_sale`. Con eso todo el Corolario FI.C sin envolvente está
en Lean; ya no queda ninguna parte «en papel». Revisión del consolidado (2026-12-23): enunciado de
`triangulo_no_sale` comprobado, compilación sin errores, 86 `#print axioms` estándar, sin `sorry`.
Integrado en el consolidado (secciones FI, catálogo de modelos y Apéndice Lean).
