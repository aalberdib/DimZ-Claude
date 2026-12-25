# Segunda lista de cambios: morfismos (25 de diciembre)

Completa a `cambios-consolidado-morfismos.md`, que sigue valiendo salvo en lo que se dice aquí. Hay dos formas de
aplicarla:

* **Si la sección todavía no está en el consolidado:** usar `seccion-morfismos-v2.tex` en lugar de
  `seccion-morfismos.tex`. Ya tiene todos los cambios de la parte B.
* **Si ya está:** aplicar los reemplazos de la parte B, uno por uno.

La vista previa `vista-previa-morfismos-v2.pdf` se compiló con estos cambios sobre una copia del consolidado.

## A. Qué cambia respecto de lo entregado el 24 de diciembre

1. **Un enunciado corregido.** La Proposición `MO.P traslaciones`, parte b), pedía que $gS_0$ fuera conmensurable. No
   alcanza: hay una $h$ lineal y biyectiva con $hS_0=S_0$ y $hS_{-1}$ no conmensurable. Ahora se pide para todo $n$, de $g$ y
   de $g^{-1}$, y el contraejemplo es el Ejemplo `MO.E un nivel`. Nada más de la sección usaba esa parte.
2. **Se cierra el abierto del paralelismo.** Subsección nueva «Cuándo se conserva el paralelismo», con
   `MO.D testigo`, `MO.T testigo`, `MO.T conserva paralelas` y `MO.E coatomos`. **No** agregar el ítem
   «Paralelismo e incrustaciones» en `11-abiertos.tex` (bloque `abierto` de la primera lista), o quitarlo si ya está.
3. **Todo lo que tenía solo prueba escrita está en Lean:** dualidad en $\mathrm{Lin}\,K$, LibreP en DosH, igualdad métrica,
   criterio del Ax3, proyección con infinitos primos, $W+L$, automorfismos lineales, $\mathrm{Lin}\,K\not\to\mathbb Q_+$,
   extensión de cuerpos, producto, defecto de distributividad y $M_3\times\mathbb Z^{(\mathbb N)}$.
   En el Ejemplo `MO.E orden` los índices pasan de $-2,-1$ a $0,1$, para que coincida con el Lean.
4. **Sigue con prueba escrita solamente:** en `MO.E orden`, que el orden de $\mathrm{Lin}\,\mathbb R$ traído a
   $\mathrm{Lin}\,\mathbb Q$ es el del Teorema `O.T lin`; en `MO.T hilbert` b), la lista GI1--GI8 se cita de la Sección de Hilbert, que tiene su propio Lean. Las
   observaciones sin línea de Lean llevan su argumento en el texto.
5. **lean_publico.** La carpeta `Morfismos` pasa de 11 a 21 archivos. Módulos nuevos: `Paralelas`, `Lineal`, `DualLin`,
   `ParalelasModelo`, `Metrica`, `Otros`, `Rombo`, `Coatomos`, `Defecto`, `Automorfismos`. No cambia ningún otro módulo; `Axiomas` se amplió.
   Usan módulos que ya están en `lean_publico` (`Transitividad`, `NoEuclidiana`, `CongruenciaIII`, `AnillosFondos`).

## B. Reemplazos en la Sección `sec.morfismos`

### Ejemplo `MO.E proyeccion`, línea de Lean

Después de:

```latex
\Lean{proyeccion\_no\_ax3, ZZ\_opcion1, duplicado\_ax1
```

agregar:

<!-- proyeccionLean -->
```latex
, proyJ\_reticular
```

### Corolario `MO.C ax3`

Después de:

```latex
$\varphi C$ es predecesor de $\varphi B$ y $\varphi D$ es sucesor de $\varphi A$.
\end{proof}
```

agregar:

<!-- ax3Lean -->
```latex
\Lean{criterio\_ax3}
```

### Ejemplo `MO.E proyectar`

Donde dice:

```latex
$\Up$ no obliga a conservar $\Dn$ cuando el nivel no se traslada.
\end{ejem}
```

poner:

<!-- proyectarLean -->
```latex
$\Up$ no obliga a conservar $\Dn$ cuando el nivel no se traslada. El mismo ejemplo, corrido, está en todo nivel.
\end{ejem}
\Lean{mas\_recta}
```

### Proposición `MO.P traslaciones`, parte b), con su prueba y un ejemplo nuevo

Donde dice:

```latex
\item[b)] En $\Lin\K$, sea $g:V\to V$ lineal y biyectiva con $gS_0$ conmensurable. Entonces $W\mapsto gW$ es un isomorfismo de traslación $\delta(gS_0)$. Por ejemplo, el
corrimiento $e_i\mapsto e_{i+1}$ tiene traslación $1$ y lleva $S_n$ en $S_{n+1}$.
\end{itemize}
\end{prop}
\Lean{trasl\_iso}
\begin{proof}
a) Suma $\delta w$ al nivel y conserva la divisibilidad. b) $gS_a$ y $gS_0$ difieren en dimensión finita, así que $gW$ es conmensurable; $g$ conserva la inclusión y las
dimensiones de los cocientes, luego $\delta(gW)-\delta(gS_0)=\delta W-\delta S_0=\delta W$. El inverso $g^{-1}$ cumple lo mismo.
\end{proof}
```

poner:

<!-- traslaciones -->
```latex
\item[b)] En $\Lin\K$, sea $g:V\to V$ lineal e inyectiva con $gS_n$ conmensurable para todo $n\in\Z$. Entonces $W\mapsto gW$ es una incrustación. Si además $g$ es biyectiva y
$g^{-1}S_n$ es conmensurable para todo $n$, es un isomorfismo de traslación $\delta(gS_0)$. Por ejemplo, el corrimiento $e_i\mapsto e_{i+1}$ tiene traslación $1$ y lleva $S_n$ en $S_{n+1}$.
\end{itemize}
\end{prop}
\Lean{trasl\_iso, lineal\_encaja, lineal\_iso, corrimiento}
\begin{proof}
a) Suma $\delta w$ al nivel y conserva la divisibilidad. b) Si $S_a\subseteq W\subseteq S_b$, entonces $gS_a\subseteq gW\subseteq gS_b$, y $gW$ es conmensurable. $W'$ está un nivel sobre $W$
si y solo si $W'=W+\gen x$ con $x\notin W$; entonces $gW'=gW+\gen{gx}$ con $gx\notin gW$, así que es una relación-T, y es inyectiva. La traslación se lee en $S_0$. Si $g^{-1}$
cumple lo mismo, $W\mapsto g^{-1}W$ es la inversa.
\end{proof}

\begin{ejem}[No basta un solo nivel] \label{MO.E un nivel}
Sea $h(e_j)=e_j-e_{j+1}$ si $j<-1$ y $h(e_j)=e_j$ si $j\ge-1$. Es biyectiva: su inversa lleva $e_j$ en $e_j+e_{j+1}+\dots+e_{-1}$ si $j<0$. Cumple $hS_0=S_0$, pero $hS_{-1}$ es el
hiperplano de $S_0$ de los vectores cuyas coordenadas suman $0$, que no contiene a ningún $S_a$ y no es un objeto de $\Lin\K$. Por eso b) pide la condición en todo $n$.
\end{ejem}
\Lean{no\_basta\_uno}
```

### Ejemplo `MO.E dual`, línea de Lean

Donde dice:

```latex
\Lean{inv\_iso, uve\_sin\_dual}
```

poner:

<!-- dualLean -->
```latex
\Lean{inv\_iso, dualidad\_lin, perp\_perp, uve\_sin\_dual}
```

### Proposición `MO.P modelos`, línea de Lean

Donde dice:

```latex
\Lean{sobre\_literal\_falla, afin\_en\_lin, Qpos\_en\_lin, existe\_beta}
```

poner:

<!-- modelosLean -->
```latex
\Lean{sobre\_literal\_falla, afin\_en\_lin, Qpos\_en\_lin, existe\_beta, lin\_no\_en\_Qpos, ext\_encaja, extS\_baja, producto\_incluye, producto\_proyecta}
```

### Corolario `MO.C distrib`

Después de:

```latex
cuyos coeficientes suman $0$: la traslación se cancela.
\end{proof}
```

agregar:

<!-- distribLean -->
```latex
\Lean{defecto\_conserva}
```

### Ejemplo `MO.E orden`, segundo punto

Donde dice:

```latex
llevando los átomos a $\gen{e_{-2}}$,
$\gen{e_{-1}}$ y $\gen{e_{-2}+e_{-1}}$, sumados a subespacios de coordenadas de índices distintos de $-2$ y $-1$, como en la Proposición~\ref{MO.P modelos}.c. En la meta hay orden; en el dominio hay rectas con exactamente
tres puntos, en todo nivel, y ninguna separación cumple (O1).
\end{itemize}
\end{ejem}
```

poner:

<!-- orden -->
```latex
llevando los átomos a $\gen{e_0}$,
$\gen{e_1}$ y $\gen{e_0+e_1}$, sumados a subespacios de coordenadas de índices distintos de $0$ y $1$, como en la Proposición~\ref{MO.P modelos}.c. En la meta hay orden; en el dominio hay rectas con exactamente
tres puntos, en todo nivel, y ninguna separación cumple (O1).
\end{itemize}
\end{ejem}
\Lean{rho3\_encaja, rombo\_tres\_puntos, tres\_puntos\_no\_AxO1}
```

### Después del Ejemplo `MO.E paralelas`

Después de:

```latex
Con $s=1/7^k$ se obtiene el ejemplo en el nivel $1-k$. Lo que se conserva siempre es ser no secantes.
\end{ejem}
```

agregar:

<!-- paralelas -->
```latex
\Lean{psi\_fuerte, uve\_paralelas, psi\_testigo, paralelas\_no\_pasan}

\subsection{Cuándo se conserva el paralelismo}

La definición de $C\pll D$ compara $C$ y $D$ con todos los objetos del modelo. En realidad basta mirar dentro de $C\Up D$, y a niveles tan bajos como se quiera.

\begin{defi}[Testigo] \label{MO.D testigo}
Sean $C\ns D$ no congruentes. $X$ es un \textit{testigo} contra $(C,D)$ si $X\,u\,C\Up D$, $X$ no está debajo de $C$, existe $m(X,C)$ y no existe $m(X,D)$.
\end{defi}

\begin{teo}[El paralelismo se ve dentro de $C\Up D$] \label{MO.T testigo}
Sea $\C$ con Ax2, Ax4 y Ax5, y sean $C\ns D$ no congruentes.
\begin{itemize}
\item[a)] $C\pll D$ si y solo si no hay testigos contra $(C,D)$ ni contra $(D,C)$.
\item[b)] Con el Ax3, si $X$ es testigo contra $(C,D)$, para todo $z<\delta X$ hay un testigo $Y\,u\,X$ de nivel $z$. Por eso, para cualquier $N\in\Z$, en a) basta mirar los $X$ con
$\delta X\le N$; por ejemplo, solo los de nivel negativo.
\end{itemize}
\end{teo}
\Lean{Testigo, paraleloDir\_iff\_testigo, testigo\_bajo, paraleloDir\_iff\_testigo\_bajo}
\begin{proof}
Sea $E=C\Up D$, de nivel $\delta C+1$. Si $F$ es $C$ o $D$ y $X\,u\,E$ no está debajo de $F$, entonces $F\Up X\cong E$. Recordemos que $d(F,X)=\delta F+\delta X-\delta(F\Up X)$ si existe $m(F,X)$, y
una unidad más si no existe.

a) $\Rightarrow$) Si $X$ es testigo contra $(C,D)$, tampoco está debajo de $D$, y $d(C,X)=\delta X-1$, $d(D,X)=\delta X$.

$\Leftarrow$) Supongamos que no hay testigos y sea $X$ cualquiera. \textit{Caso 1: existe $m(X,E)$.} Sea $Y=X\Dn E$. Las cotas inferiores comunes de $F$ y $X$ son las de $F$ e $Y$, y por el Ax4
\[
d(F,X)=\begin{cases}\delta Y-1&\text{si $Y$ no está debajo de $F$ y existe $m(Y,F)$,}\\ \delta Y&\text{en otro caso.}\end{cases}
\]
Si $Y\,u\,C$, no existe $m(Y,D)$, porque $C$ y $D$ no tienen cota inferior común, y los dos valores son $\delta Y$. Lo mismo si $Y\,u\,D$. Si $Y$ no está debajo de ninguno, existe $m(Y,C)$ si y solo si existe
$m(Y,D)$, porque $Y$ no es testigo, y los valores coinciden.

\textit{Caso 2: no existe $m(X,E)$.} Entonces no existen $m(C,X)$ ni $m(D,X)$, y hay que ver que $\delta(C\Up X)=\delta(D\Up X)$. Si $D\,u\,C\Up X$ y $C\,u\,D\Up X$, los dos son congruentes con $E\Up X$. Si no
vale ninguna de las dos, los dos están un nivel debajo de $E\Up X$. Falta descartar que valga una sola, por ejemplo $C\,u\,D\Up X$ y no $D\,u\,C\Up X$. Por el Ax5 hay $P\ns Q$ con $P\,u\,D$, $Q\,u\,X$ y
$\delta P=d(D,X)$. Se tiene $\delta(X\Up P)=\delta X+1$. Sea $V=(X\Up P)\Dn E$, que existe porque $P$ es cota inferior; por el Ax4, $\delta V=\delta P+1$. $V$ no está debajo de $D$, porque si no $\delta(D\Up X)$ sería menor, y
existe $m(V,D)$, porque $P\,u\,V$. Tampoco existe $m(V,C)$: si $Z\,u\,V$ y $Z\,u\,C$, $Z$ no está debajo de $X$, luego $X\Up Z\cong X\Up P$ y $P\,u\,C\Up X$; como $P$ no está debajo de $C$, sería
$D\,u\,E\cong C\Up P\,u\,C\Up X$. Entonces $V$ es testigo contra $(D,C)$, y es absurdo.

b) Sea $Z=X\Dn C$, con $\delta Z<\delta X$. Por el Teorema~\ref{6.T construccion a} hay $Y\,u\,X$ de nivel $z$, con $m(Y,Z)$, tal que toda cota superior común de $Y$ y $Z$ está sobre $X$. Entonces $Y$ no
está debajo de $C$, existe $m(Y,C)$ y no existe $m(Y,D)$.
\end{proof}

\begin{teo}[Cuándo una incrustación conserva $\pll$] \label{MO.T conserva paralelas}
Sean $\C$ y $\mathcal A$ con Ax2, Ax4 y Ax5, $\mathcal A$ también con el Ax3, $\varphi:\C\to\mathcal A$ una incrustación fuerte y $N\in\Z$.
\begin{itemize}
\item[a)] $X$ es testigo contra $(C,D)$ si y solo si $\varphi X$ lo es contra $(\varphi C,\varphi D)$.
\item[b)] $\varphi$ conserva $\pll$ si y solo si, para todo par $C\ns D$ no congruente de $\C$: si en $\mathcal A$ hay un testigo de nivel $\le N$ contra $(\varphi C,\varphi D)$ o $(\varphi D,\varphi C)$, en $\C$ hay un
testigo contra $(C,D)$ o $(D,C)$.
\item[c)] Basta que la imagen sea densa desde abajo: si $Y\in\mathcal A$ no está debajo de $\varphi B$, hay $X\in\C$ con $\varphi X\,u\,Y$ y $X$ no debajo de $B$.
\item[d)] Basta que en $\mathcal A$ todo par de \nsnombre\ sea paralelo, como en LibreP y en $\Af\K$ (Proposición~\ref{8.P modelos}).
\end{itemize}
\end{teo}
\Lean{testigo\_imagen, conserva\_iff, conserva\_de\_densa, conserva\_de\_meta, refleja\_paralelas}
\begin{proof}
a) $\varphi$ conserva y refleja $u$ y la existencia de $m$, y $\varphi(C\Up D)\cong\varphi C\Up\varphi D$. b) Es el Teorema~\ref{MO.T testigo} en los dos modelos. c) Sea $Y$ testigo contra $(\varphi C,\varphi D)$. Hay $X$ con
$\varphi X\,u\,Y$ y $X$ no debajo de $C$, y $Z$ con $\varphi Z$ debajo de $Y$ y de $\varphi C$. $X\Up Z$ es testigo contra $(C,D)$: no existe $m(X\Up Z,D)$ porque $\varphi(X\Up Z)\,u\,Y$. d) Ser no secantes se conserva.
\end{proof}

\noindent La condición b) habla solo de objetos de $\mathcal A$ debajo de $\varphi C\Up\varphi D$, y de nivel tan bajo como se quiera. Es lo que falla en el Ejemplo~\ref{MO.E paralelas}: $\ell_3+C(s)$ es testigo contra
$(\varphi(2s),\varphi(3s))$ y en LibreP no hay ninguno. En cambio, no se puede mirar solo el nivel de $C$ y $D$:

\begin{ejem}[El nivel de $C$ y $D$ no basta] \label{MO.E coatomos}
Para $a\in\Z$ sean $C=S_{a+3}$, $D=S_{a+2}+\gen{e_{a+3}}$ y $T=S_a+\gen{e_{a+3}}$, y en $\LinO$ (Teorema~\ref{NE.T omega}) tomemos como región visible $\Omega=V\setminus(S_{a+2}\cup T)$. $C\cap D=S_{a+2}$ no tiene vectores visibles, así que
$C\ns D$, con $C\Up D=S_{a+4}$. Si $X\,u\,S_{a+4}$ tiene el nivel $a+3$ y no es $C$ ni $D$, existe $m(X,C)$ si y solo si existe $m(X,D)$: las dos intersecciones tienen nivel $a+2$, y cada una es invisible
solo si es $S_{a+2}$. Sin embargo $C\nparallel D$: $X=S_a+\gen{e_{a+2},e_{a+3}}$, un nivel más abajo, corta a $C$ en $S_a+\gen{e_{a+2}}$, que es visible, y a $D$ en $T$, que no lo es. Sobre el fondo $S_a$, $C$ y $D$ son planos con una recta
ideal común, y $X$ es la recta que une un punto de $C$ con un punto ideal de $D$ que no está en $C$.
\end{ejem}
\Lean{co\_no\_secantes, co\_coatomos, co\_no\_paralelas}
```

### Observación `MO.O metrica`

Después de:

```latex
lo existencial pide que la imagen sea suficientemente grande.
\end{obs}
```

agregar:

<!-- metricaLean -->
```latex
\Lean{metrica\_atras, inc\_entre, III1\_se\_pierde, metrica\_no\_baja}
```

## C. `10-lean.tex`: filas que se agregan después de las de la primera lista

<!-- lean2 -->
```latex
Teorema~\ref{MO.T testigo} & \lean{paraleloDir\_iff\_testigo}, \lean{testigo\_bajo}, \lean{paraleloDir\_iff\_testigo\_bajo} \\ \hline
Teorema~\ref{MO.T conserva paralelas}, Ejemplos~\ref{MO.E paralelas}, \ref{MO.E coatomos} & \lean{testigo\_imagen}, \lean{conserva\_iff}, \lean{conserva\_de\_densa}, \lean{conserva\_de\_meta}, \lean{paralelas\_no\_pasan}, \lean{co\_coatomos}, \lean{co\_no\_paralelas} \\ \hline
Proposiciones~\ref{MO.P traslaciones}.b, \ref{MO.P modelos}.d--f, Ejemplos~\ref{MO.E un nivel}, \ref{MO.E dual} & \lean{lineal\_iso}, \lean{no\_basta\_uno}, \lean{dualidad\_lin}, \lean{lin\_no\_en\_Qpos}, \lean{ext\_encaja}, \lean{producto\_incluye}, \lean{producto\_proyecta} \\ \hline
Corolarios~\ref{MO.C ax3}, \ref{MO.C distrib}, Ejemplos~\ref{MO.E proyeccion}, \ref{MO.E proyectar}, \ref{MO.E orden}, Observación~\ref{MO.O metrica} & \lean{criterio\_ax3}, \lean{defecto\_conserva}, \lean{proyJ\_reticular}, \lean{mas\_recta}, \lean{rho3\_encaja}, \lean{rombo\_tres\_puntos}, \lean{III1\_se\_pierde}, \lean{metrica\_no\_baja} \\ \hline
```
