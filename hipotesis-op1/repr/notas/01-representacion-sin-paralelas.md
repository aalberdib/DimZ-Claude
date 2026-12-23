# ¿Los modelos sin paralelas son solo los de exponentes?

Tarea «Estudiar si los modelos sin paralelas son solo los de exponentes»
(16 de diciembre de 2026). Código: `repr/lean/` (Lean sin `sorry`, 18475 tareas, axiomas estándar).

## 1. Enunciado preciso

Sistema completo de la opción 1: D0–D2, Ax1, Ax2O (Ax2.0, a, b), Ax3O, ModularO (Ax4), AxDireccion (Ax5).
«Sin paralelas» = toda pareja tiene `m` (`mExiste A B`).

En el modelo de exponentes `Libre ι U` de dimz-inicio un objeto es un vector `v : ι →₀ ℤ` (con etiqueta),
`A ≤ᵤ B ⟺ A.v ≤ B.v`, `A ≅ B ⟺ A.v = B.v` y `δA = deg A.v` (suma de coordenadas). Por eso
«𝒞/≅ con su δ es isomorfo al cociente de un `Libre ι U`» equivale a:

> **Representable 𝒞 ι**: existe `φ : 𝒞 → (ι →₀ ℤ)` sobreyectiva con `A ≤ᵤ B ⟺ φA ≤ φB` y `deg(φA) = δA`.

Pregunta: ¿todo modelo del sistema completo sin paralelas es `Representable` para algún `ι`?

## 2. Respuesta: no

**Teorema (`Dimz.Exponentes.respuesta_negativa`).** Para todo cuerpo `K`, el retículo lineal `Lin K`
(subespacios de `V = ℤ →₀ K` encajonados entre dos colas `S a ≤ W ≤ S b`, ordenados por inclusión, con la
dimensión relativa como δ) cumple Ax1, Ax2O, Ax3O, ModularO y AxDireccion, toda pareja tiene `m`, y no es
representable para **ningún** `ι`. Más aún: no existe ningún `φ : Lin K → ι →₀ ℤ` que lea `≤ᵤ` y δ, aunque
no sea sobreyectivo. Caso concreto: `respuesta_negativa_Q` (K = ℚ).

**Por qué.** `Lin K` contiene un rombo `M3` (`Dimz.Sato.rombo`): con `e₀, e₁` los vectores básicos,
`S0 ≤ X = S0 + ⟨e₀⟩, Y = S0 + ⟨e₁⟩, Z = S0 + ⟨e₀ + e₁⟩ ≤ S2`, niveles 0, 1, 1, 1, 2, y `X, Y, Z` dos a dos
incomparables. En `ι →₀ ℤ` el orden es distributivo (coordenada a coordenada), y un retículo distributivo
graduado no tiene rombos (`sin_rombo`): si `x ⊔ y = w` y `z ⊓ x = z ⊓ y = v`, entonces
`z = z ⊓ (x ⊔ y) = (z ⊓ x) ⊔ (z ⊓ y) = v`, imposible por niveles. Un encaje que lea `≤ᵤ` y δ llevaría el rombo
a `ι →₀ ℤ` (`no_encaje_de_rombo`).

## 3. Lo que sí vale: la caracterización correcta

**Teorema (`Dimz.RedModular.sistema_sin_paralelas`).** Todo retículo graduado modular sin extremos, con pasos de
a uno y las condiciones de orden de Ax3 (clase `RedModular`: `mono`, `intermedio`, `abajo`, `cubre`, `fuera`,
`δ(A ⊔ B) + δ(A ⊓ B) = δA + δB`) es un modelo del sistema completo en el que toda pareja tiene `m`; en él `≅`
es la igualdad, `≤ᵤ` es el orden, `m = δ(A ⊓ B)`, `M = δ(A ⊔ B)`, `A ⇧ C = A ⊔ C` y `B ⇩ D = B ⊓ D`.

Recíprocamente (según las notas 16 y 17 de dimz-inicio, no reprobado aquí): en un modelo sin paralelas el cociente
`𝒞/≅` es un retículo (Ax2O da supremo e ínfimo) graduado por δ y modular por Ax4. Así, la lectura correcta es:

> **Modelos sin paralelas = retículos ℤ‑graduados modulares (con las condiciones de Ax3)**, no «modelos de exponentes».

En los modelos de exponentes el orden es **distributivo** y cada intervalo es una caja (producto de cadenas).
`Lin K` muestra que la distributividad no se sigue de los axiomas. Caracterizar exactamente cuáles retículos
graduados son de exponentes queda fuera de esta tarea.

## 4. Pista adicional (solo en papel, sin verificar en Lean)

Aun pidiendo distributividad parece no bastar: los conjuntos hacia abajo de ℤ² que difieren en finitos puntos
de `D0 = {p + q < 0}` forman un retículo distributivo graduado (δ = puntos agregados − puntos quitados). Su
intervalo entre `D0` y `D0 ∪ {(0,0), (1,0), (0,1), (1,1)}` tiene niveles de tamaño 1, 1, 2, 1, 1, que no es el
perfil de ninguna caja de ℤ^(ι) de altura 4. No comprobé aquí que este retículo cumpla Ax3O; queda como
conjetura.

## 5. Qué cambia al permitir paralelas

* Con parejas sin `m`, `𝒞/≅` deja de ser un retículo: falta el ínfimo para esas parejas (solo queda una cota
  superior común por Ax2.0). La comparación natural ya no es «isomorfo a `ℤ^(ι)`», sino «subconjunto de un
  `ℤ^(ι)` con el orden heredado», como el modelo `LibreP` de la otra tarea (números 2s, 3s, 6s de ℚ₊).
* La obstrucción del rombo **no usa `m`**: `no_encaje_de_rombo` vale para cualquier conglomerado. Todo modelo
  con paralelas que contenga un rombo tampoco encaja en exponentes. Que el modelo afín de dimz-inicio
  contenga uno es lo esperable (contiene subespacios lineales), pero no lo probé.
* Ax5 deja de ser automático: con `m` siempre, `axDireccion_de_m_siempre` lo da gratis; con paralelas hay que
  verificar la fórmula `sin_m`, que es donde falla Bloques.

## 6. Archivos

| Archivo | Contenido |
|---|---|
| `Dimz/RedModular.lean` | clase `RedModular`, puente y `sistema_sin_paralelas` |
| `Dimz/Conmensurables.lean` | colas, ventanas, `Conm`, `dimRel`, fórmula modular, `paso`, `elige` (adaptado de `ModeloAfin.lean` de dimz-inicio) |
| `Dimz/Lineal.lean` | `Lin K`, instancia `RedModular`, `sistema_lineal`, `rombo` |
| `Dimz/Exponentes.lean` | `deg`, distributividad, `sin_rombo`, `Representable`, `TieneRombo`, `no_encaje_de_rombo`, `respuesta_negativa(_Q)` |
| `Dimz/Seccion1–4.lean`, `OpcionBase.lean` | base mínima copiada sin cambios de `hipotesis-op1/lean/Dimz` |
| `build.log`, `axiomas.log` | compilación (18475 tareas) y `#print axioms` (solo `propext`, `Classical.choice`, `Quot.sound`) |
