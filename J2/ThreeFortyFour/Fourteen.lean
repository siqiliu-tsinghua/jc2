module

public import J2.ThreeFortyFour.Splits
public import J2.Fourteen23.Rows
public import J2.Poles.NestedSplit
public import J2.PowerTrace.Budget
public import J2.RatioMoment.Zoom

/-! # A terminal fourteenfold point on the twelvefold cover -/

@[expose] public section
noncomputable section
namespace J2.ThreeFortyFour.Fourteen
open Polynomial Residue Poles Cluster GD

variable {K : Type*} [Field K] {P Q R U V : Plane K} {F : K[X]} {J v : K}
    {x y : ℤ} {i j m : ℕ}

/-- The twelfth-root parameter forces an extra factor of three in the gap. -/
private theorem gap (hp : Grid P 1 12 x) (h : Bound (inward 3 1) P (-((3:ℤ)*m)))
    (hn : (initialCol P 3 1 m).natDegree = m) (hm : 0 < m)
    (hj : j ≤ m) (hnd : ¬3 ∣ m-j) : (initialCol P 3 1 m).coeff j = 0 := by
  have he : initialCol P 3 1 m = col (front P m 3 1) := h.border_reindex 1
  have htop : (initialCol P 3 1 m).coeff m ≠ 0 := by
    have hn' : initialCol P 3 1 m ≠ 0 := by intro e; rw [e,natDegree_zero] at hn; omega
    have ht : (initialCol P 3 1 m).coeff (initialCol P 3 1 m).natDegree ≠ 0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hn'
    rwa [hn] at ht
  rw [he] at htop ⊢
  by_contra hz
  obtain ⟨q,_,hh,hd⟩ := hp.gap (by decide : Nat.Coprime 3 1) (by decide) hz htop (by omega)
  omega

variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
private theorem fixed (h : Chart P Q 2 3 46 23 14) (hp : Grid P 1 12 x)
    (path : Shifts 2 3 23 14 P Q U V) : U = P ∧ V = Q := by
  induction path with
  | refl => exact ⟨rfl,rfl⟩
  | push _ t _ s hz ih =>
    obtain ⟨rfl,rfl⟩ := ih
    have hg := hp.pure s hz h.rp h.kp h.first.mem
    obtain ⟨d,e,u⟩ := h.cut t
    have hh := u.weight
    have := u.dp
    omega

theorem tie (h : Face 2 3 46 23 26 P Q F J) (hz : F.rootMultiplicity 0 = 14)
    (hp : Grid P 1 12 x) (hq : Grid Q 1 12 y) : Tie P Q 2 3 14 3 1 := by
  have g := h.at_zero hz (by decide)
  obtain ⟨_,_,path,_,t⟩ := g.forced_grid g.parent_index hp hq (by decide +kernel)
    (by decide : Nat.Coprime 3 1) rfl
  obtain ⟨rfl,rfl⟩ := fixed g hp path
  exact t

private theorem signal (h : Face 2 3 46 23 26 P Q F J) (hz : F.rootMultiplicity 0 = 14)
    (hp : Grid P 1 12 x) (hq : Grid Q 1 12 y) (t : Tie P Q 2 3 14 3 1)
    (hv : Value P (J2.y K^j*Q) 28 256 i v) (he : i = 45+3*j) (hj : j = 0 ∨ j = 3) :
    v ≠ 0 := by
  have g := h.at_zero hz (by decide)
  obtain ⟨L,hL,_⟩ := order_factor h.monic.ne_zero 0
  rw [hz] at hL
  have e := t.endForm (P := P) (Q := Q) (z := 0) g (by simp [center]; exact .refl)
    h.first h.second (h.centered 0) hL (d := 4) rfl (by decide) rfl
  have e' : EndForm 2 3 14 3 (initialCol P 3 1 28) (initialCol Q 3 1 42)
      (L.eval 0) ((↑(1:ℕ):K)*J/↑(4:ℕ)) :=
    ⟨e.da,e.db,e.leadA,e.leadB,fun _ => gap hp t.first e.da (by decide),
      fun _ => gap hq t.second e.db (by decide),e.eqn⟩
  have hy := MomentOrder.y_lead K 3 1 j
  obtain ⟨hb,hd⟩ := hy.1.initial_mul t.second
  obtain ⟨T,hT,ht,hdv⟩ := hv.leading (by decide) t.ap t.bp t.first hb (by omega) (by omega) e.da
  rw [hd,hy.2] at hdv
  have hw := Fourteen23.moment e' (by norm_num [h.jn]) (i := 5+j/3)
    (by omega) (by omega) (w := j) (by omega) hT hdv
  rw [ht] at hw
  exact left_ne_zero_of_mul hw

private theorem selected (h : Face 2 3 46 23 26 P Q F J) (hz : F.rootMultiplicity 0 = 14)
    (hl : ∀ z, z ≠ 0 → F.rootMultiplicity z ≤ 1) (hi : i ≤ 57)
    (hv : AtIndex P (J2.y K^j*Q) 52 256 i v) :
    Value P (J2.y K^j*Q) 28 256 i v := by
  obtain ⟨B,R,hb,rfl⟩ := hv
  have he := hb.border_of_degree (by decide) (f := F^2) (c := 1) (h.monic.pow 2)
    (by rw [natDegree_pow,h.degree]) one_ne_zero (by rw [map_one,one_mul,h.first])
  have hs := hb.select_power (z := 0) (k := 28) (i := i)
    (by rw [he,order_pow h.monic.ne_zero,hz]) (by decide) (by decide)
    (by omega : i+2*(2*46) < 256) (h.source.multiple _) (by
      intro z hn _
      rw [he,order_pow h.monic.ne_zero]
      have := hl z hn
      have hu : (↑(2*46:ℕ)+i-↑(3*46:ℕ):ℤ) ≤ 11 := by omega
      exact ⟨by omega,lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu (Int.natCast_nonneg _))
        (by omega)⟩)
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hs

omit [CharZero K] [IsAlgClosed K] in
private theorem on_grid {n : ℕ} (h : Bound (inward 1 12) P (-((↑(1:ℕ):ℤ)*n))) (a : K) :
    Grid (MvPolynomial.C a*focus 1 12 n P) 1 12 (-n) := by
  have he := (grid_C a 1 12).mul ((grid_one P).zero_child (a := 1) (b := 12) h)
  simpa [centerFace,focus] using he

theorem leading (h : Chart P Q 2 3 6 2 26)
    (hv : Value P (J2.y K^j*Q) 52 100 i v) (hj : j ≤ 4) (hi : 3*i ≤ 18+j) :
    v = 0 ↔ 3*i < 18+j := by
  obtain ⟨H,L,t,c,s,_,ho,hL⟩ := unique_split h h.parent_index (by decide +kernel)
    choices26 (by decide)
  by_cases he : 12*i+51 < j+78
  · have hb := ((MomentOrder.y_lead K 1 12 j).1.initial_mul t.second).1
    have hz := hv.early (by decide) t.ap t.bp t.first hb (by omega) (by omega)
    exact iff_of_true hz (by omega)
  obtain ⟨a,b,J,ha,hb,hf⟩ := normalized_child h t c s
  have hl (z : K) (hz : z ≠ 0) : (unitLeading (col H)).rootMultiplicity z ≤ 1 := by
    rw [ho.order hz]
    have hd : L.natDegree = 1 := by rw [← Opposite.masses_total,hL]; rfl
    exact (order_le_degree L _).trans_eq hd
  have hp := on_grid t.first a
  have hq := on_grid t.second b
  have ht := tie hf ho.order_zero hp hq
  have hs : RatioMoment.Step 12 52 78 P Q (MvPolynomial.C a*focus 1 12 52 P)
      (MvPolynomial.C b*focus 1 12 78 Q) :=
    ⟨t.bp,by decide,by simpa using t.first,by simpa using t.second,a,b,ha,hb,rfl,rfl⟩
  let l := 12*i+51-(j+78)
  obtain ⟨d,hd,hdv⟩ := hs.descend hv (j := l) (M := 256) (by unfold l; omega) (by omega)
  have hw := selected hf ho.order_zero hl (by unfold l; omega) hdv
  rcases hi.eq_or_lt with hi|hi
  · have hn := signal hf ho.order_zero hp hq ht hw (by unfold l; omega) (by omega)
    exact iff_of_false (right_ne_zero_of_mul hn) (by omega)
  have hq' := ((MomentOrder.y_lead K 3 1 j).1.initial_mul ht.second).1
  have hh := hw.early (by decide) ht.ap ht.bp ht.first hq' (by unfold l; omega) (by omega)
  exact iff_of_true ((mul_eq_zero.mp hh).resolve_left hd) hi

end J2.ThreeFortyFour.Fourteen
