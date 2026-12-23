# Mapa de «Axiomas de Orden, Parte II» (fuente: orden/fuente/Axiomas_de_Orden_Parte_II.tex)

Lectura bajo la opción 1: M(A,B) = mín δ(u*(A,B)), Ax4 del paper = modular, Ax5 del paper = dirección.
En el modelo abstracto de la opción 1 (retículo valuado: retículo + v estrictamente monótona + modular)
≅ es =, ↑ es ⊔, ↓ es ⊓ y δ es v.

| Sección (líneas) | Contenido | Objetos clave |
|---|---|---|
| Introducción (83) | Motivación: generalizar el grupo II (orden) de Hilbert | — |
| §1 Teoría axiomática (94–196) | Repaso de conglomerados, congruencia, incidencia, ecuaciones fundamentales | Ax1–Ax3 del paper |
| §2 Regularidad pivotal (198–293) | Par 1-pivotal (A,R), pivote derecho [A;R⟩, funciones pivotales ↑/↓ finitas, resultado final | = Props. 94–98 del paper (ya revisadas en resto/) |
| §3 Pares pivotales (295–553) | Existencia de pares, 1-m-acotación, ternas triangulizables Δ{A,B,C}, «no vacuidad», equivalencia de ternas | Def. Δ, Prop. «admite ternas» |
| §4 C-linealización (555–668) | C-rayo r : D → P(D), C-linealizable, orden B < C ⇔ r(C) ⊊ r(B), «C-está entre», intervalos | Defs. de rayo y de «entre» |
| §5 Axiomática de orden (670–701) | Nuevo Ax4 (Orden: (a) ]B,C[ ≠ ∅, (b) r(C)−{C} ≠ ∅) y nuevo Ax5 (Pasch, conclusión δ(φ(E)↓(A↑C)) = δA) | Choque de nombres con Ax4/Ax5 del paper |
| §6 Hilbert (703–791) | Reformulación de Hilbert II.1–II.4 (Efimov), regularidad pivotal d), Props. II.1–II.4 | II.3 dice «al menos uno»; II.4 sin terminar |
| Anexo 1 (793–818) | Conglomerado cociente | ya cubierto en hilbert/ (Puente.lean) |
| Anexo 2 (820–930) | Conjuntos linealizables = totalmente ordenados | orden invertido respecto de §4 |
| Anexo 3 (932–fin) | Contraejemplo de una técnica de Hilbert | incompleto |

Proyecto Lean: orden/lean (librerías Dimz, Hilbert, Consolidado, Resto copiadas; nueva librería Orden).
