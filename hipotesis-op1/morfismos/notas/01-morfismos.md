# Morfismos entre conglomerados: resultados

Sistema: Ax1, Ax2, Ax3.a, Ax3.b, Ax4, Ax5. Todo se hace con definiciones; no se agrega ningún axioma. Los
ejemplos tienen objetos en todos los niveles de ℤ. Las pruebas están en `../latex/seccion-morfismos.tex` y en
`../lean/`.

## Qué conserva cada noción

| Noción | Conserva | No conserva |
|---|---|---|
| p-dim y c-función biyectiva | nivel y clases | `t`, `u`, `M`, `m` y cualquiera de los axiomas |
| relación-T | `t`; traslada todo el nivel en una constante | `≅` y `u` (hace falta que sea c-función) |
| relación-T y c-función (homomorfismo) | `t`, `u`, `≅`, cotas comunes; `M` no sube, `m` no baja | `↑`, `↓`; puede juntar puntos |
| relación-T y c-función inyectiva (incrustación) | además refleja `t`, `u`, `≅`; `M`, `m`, `↑`, `↓`, ínfimo ideal, grupo I de Hilbert | la no existencia de `m` |
| incrustación fuerte (refleja `m`) | además dirección común y pares no secantes; refleja el paralelismo | el paralelismo hacia la meta |
| isomorfismo módulo `≅` | Ax2 a Ax5 en los dos sentidos; Ax1 si `t` vale en los dos sentidos | |
| morfismo reticular sobreyectivo | `↑`, `↓`; Ax2, Ax4 y Ax5 pasan a la meta | nivel, `t`, Ax1, Ax3 |
| antimorfismo | invierte nivel, `t` y `u`; intercambia `↑` con `↓` y Ax3.a con Ax3.b | |

## Resultados principales

1. **Rigidez.** Si el dominio cumple Ax2, Ax4 y Ax5 y la meta Ax2, para una relación-T que es c-función son
   equivalentes: ser c-inyectiva, reflejar `u`, conservar `↑` y conservar `M` (salvo la traslación). Las
   hipótesis son necesarias: hexágono, gancho, dos objetos sueltos y rejilla en la corbata.
2. **Axiomas que se reflejan.** Un encaje en un modelo da Ax2, Ax4 y Ax5 en el dominio si y solo si la imagen es
   cerrada por `↑`, cerrada por `↓` donde hay cota inferior, y tiene los pares no secantes que pide Ax5.
3. **Axiomas que pasan.** La imagen reticular de un modelo cumple Ax2, Ax4 y Ax5, sin suponer nada del nivel.
   Ax3 no pasa (`q ↦ (v₂ q, v₃ q)`, de ℚ₊ sobre ℤ²) ni Ax1 (duplicado).
4. **Cocientes.** El único cociente que conserva a la vez el nivel y `↑` es el de `≅`.
5. **Dualidad.** El dual de un modelo es modelo si y solo si todo par tiene `m`.
6. **Modelos.** ℚ₊ se incrusta en Lin K para todo cuerpo K, y Lin K no se incrusta en ℚ₊. Af K ⊂ Lin K y
   LibreP ⊂ ℚ₊ son incrustaciones que no reflejan `m`.
7. **Hilbert, orden, igualdad métrica.** Las incrustaciones conservan el grupo I y las ventanas generadas. Una
   separación con (O1) y (O2) se trae hacia atrás con S1 a S5 y (O2); S6 puede fallar. III.1 también puede fallar.
8. **Imagen de una función p-dim.** Hay alguna relación `t'` con D0, D1 y D2 en la imagen si y solo si la imagen
   tiene al menos dos objetos en cada nivel. `q ↦ 2^(δq)` no la tiene.

## Con prueba escrita y sin formalizar

Automorfismos de Lin K por aplicaciones lineales; dualidad `W ↦ W^⊥`; proyección desde una recta; proyección
sobre los exponentes de un conjunto infinito de primos; criterio para que Ax3 pase a la meta; que Lin K no se
incrusta en ℚ₊; extensión de cuerpos; distributividad; `M₃ × ℤ^(ℕ)` en Lin ℚ; LibreP en DosH; igualdad métrica.

## Abierto

Una condición simple sobre la imagen que equivalga a conservar el paralelismo.
