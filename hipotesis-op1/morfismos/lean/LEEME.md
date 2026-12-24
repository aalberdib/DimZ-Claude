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
| `Axiomas` | `#print axioms` de los 201 resultados; salida en `logs/axiomas-morfismos.log` |

No hay `sorry`. Los resultados usan solo `propext`, `Classical.choice` y `Quot.sound`.
