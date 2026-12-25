# Lean: morfismos

Lean 4.37.0 y Mathlib, sobre el proyecto `consolidado/lean_publico`. Para compilar: copiar la carpeta
`Morfismos` a ese proyecto y agregar a `lakefile.toml`

```toml
[[lean_lib]]
name = "Morfismos"
globs = ["Morfismos.+"]
```

| Archivo | Contenido |
|---|---|
| `Basico` | condiciones (T), (C), (I), (S), p-dim, traslación; composición; relaciones-T y `u`; desigualdades |
| `Rigidez` | teorema de rigidez e incrustaciones |
| `Heredada` | estructura en la imagen de una función p-dim |
| `Transporte` | encajes: qué axiomas se reflejan; isomorfismos; cocientes |
| `Limites` | contraejemplos dentro de ℚ₊ |
| `CFuncion` | c-funciones como relaciones; p-dim c-biyectiva no conserva ningún axioma |
| `Dual` | dual, inversión, traslaciones y potencias en ℚ₊ |
| `Reticulo` | morfismos reticulares: Ax2, Ax4 y Ax5 pasan a la imagen |
| `Modelos` | Af K en Lin K, ℚ₊ en Lin K |
| `HilbertOrden` | grupo I, ventanas generadas y separación |
| `Paralelas` | el paralelismo se ve dentro de `C ⇧ D` (testigos); cuándo una incrustación lo conserva |
| `ParalelasModelo` | LibreP en DosH K: `2s ∥ 3s` y sus imágenes no lo son, en todo nivel |
| `Coatomos` | no basta mirar el nivel de `C` y `D` |
| `Lineal` | aplicaciones lineales, corrimiento |
| `Automorfismos` | cuáles dan automorfismos de Lin K; no basta pedirlo en un nivel |
| `DualLin` | `W ↦ W^⊥` en Lin K |
| `Otros` | criterio del Ax3, proyección, extensión de cuerpos, producto, `W + ⟨v⟩`, Lin K no cabe en ℚ₊ |
| `Rombo` | `M₃ × ℤ^(ℕ)` en Lin K; rectas con tres puntos |
| `Defecto` | el defecto de distributividad se conserva |
| `Metrica` | igualdad métrica hacia atrás; de ℝ a ℚ se pierde III.1 |
| `Axiomas` | `#print axioms` de los 344 resultados; salida en `logs/axiomas-morfismos.log` |

No hay `sorry`. Los resultados usan solo `propext`, `Classical.choice` y `Quot.sound`.
