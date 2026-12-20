module

public import J2.Five400.Quintic
public import J2.FourClusters.Lift

/-! # Polynomial shifts in the terminal variable -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]


open FourClusters (atCurve atCurve_border)
open MvPolynomial (pderiv)
open GD (Agree)

variable {M : Plane K → K[X]}


variable {o : Fin 5 → Point K} {b₀ : Point K}
    {ζ μ η : Fin 5 → K[X]} {ξ : Fin 5 → K}

section
omit [CharZero K] [IsAlgClosed K]

theorem border_move (p : K[X]) (P : Plane K) :
    border (translateY p P) = (border P).comp (X+C (p.eval 0)) := by
  rw [translateY,border_subst,map_add,border_y,border_along]

theorem move_index (h : AtIndex P Q m N i v) (hm : 0 < m) (p : K[X]) :
    AtIndex (translateY p P) (translateY p Q) m N i v := by
  obtain ⟨D,R,h,rfl⟩ := h
  obtain ⟨V,H,Z,T,hc,hp,hq⟩ := h.data
  have hb : Bound (axis 1) R (↑(m-1:ℕ)) := by rw [Nat.cast_sub hm,Nat.cast_one]; exact h.low
  refine ⟨translateY p D,translateY p R,⟨⟨h.monic.bound.translateY p,
    (h.monic.bound.translateY_top p).trans h.monic.top⟩,?_,
    translateY p V,translateY p H,translateY p Z,translateY p T,?_,?_,?_⟩,?_⟩
  · have := hb.translateY p
    rw [Nat.cast_sub hm,Nat.cast_one] at this
    exact this
  · rw [border_move,border_move]
    exact hc.map (compRingHom _)
  · simp [hp,translateY]
  · simp [hq,translateY]
  rw [← slice_coeff,hb.translateY_top,slice_coeff]

theorem move_top (p : K[X]) (hd : A.natDegree = m) :
    (A.comp (X+C (p.eval 0))).coeff m = A.coeff m := by
  have ht : (A.comp (X+C (p.eval 0))).natDegree = m := by
    rw [natDegree_comp,natDegree_X_add_C,mul_one,hd]
  have hc := leadingCoeff_comp (p := A) (q := X+C (p.eval 0))
    (by rw [natDegree_X_add_C]; decide)
  rw [(monic_X_add_C _).leadingCoeff,one_pow,mul_one,leadingCoeff,leadingCoeff,hd,ht] at hc
  exact hc

theorem move_pair (h : EndForm 3 4 3 1 (border U) (border V) u J) (p : K[X]) :
    EndForm 3 4 3 1 (border (translateY p U)) (border (translateY p V)) u J := by
  rw [border_move,border_move]
  refine ⟨by rw [natDegree_comp,natDegree_X_add_C,mul_one,h.da],
    by rw [natDegree_comp,natDegree_X_add_C,mul_one,h.db],
    (move_top p h.da).trans h.leadA,(move_top p h.db).trans h.leadB,
    fun _ _ he => (he (one_dvd _)).elim,fun _ _ he => (he (one_dvd _)).elim,?_⟩
  have he := congrArg (fun g : K[X] => g.comp (X+C (p.eval 0))) h.eqn
  simp only [sub_comp,mul_comp,natCast_comp,C_comp] at he
  simp only [derivative_comp,derivative_add,derivative_X,derivative_C,add_zero,one_mul]
  exact he

theorem move_bound {n : ℤ} (h : Bound (dir (-1) 5) U n) (p : K[X]) :
    Bound (dir (-1) 5) (translateY p U) n := by
  apply h.subst (bound_x K _)
  apply (bound_y K _).add
  intro d hd
  have := along_bound p _ hd
  rw [wt_axis] at this
  rw [wt_dir,dir_one]
  omega

theorem move_pull (p q : K[X]) (G : Plane K) :
    pull (p+X^6*q) G = translateY q (pull p G) := by
  simp only [pull,translateY,subst_subst,subst_x,subst_y,map_mul,map_pow,map_add,
    subst_along,along_X]
  congr 2
  ring
@[simp] theorem move_cancel (p : K[X]) (G : Plane K) :
    translateY p (translateY (-p) G) = G := by
  simp [translateY,subst_subst,subst_along]

theorem move_measure (h : Measure U V 9 64 M) (p : K[X]) :
    Measure (translateY p U) (translateY p V) 9 64 (fun G => M (translateY (-p) G)) := by
  refine ⟨fun G H => ?_,fun A G => ?_,fun G i => ?_⟩
  · rw [map_add,h.add]
  · rw [map_mul,show translateY (-p) (along A) = along A from subst_along ..,h.scalar]
  · simpa only [map_mul,move_cancel] using
      move_index (h.read (translateY (-p) G) i) (by decide) p

def Point.move (o : Point K) (q : K[X]) : Point K :=
  ⟨o.z,translateY q o.U,translateY q o.V,o.p+X^6*q,o.d,fun G => o.μ (translateY (-q) G)⟩

theorem Valid.move (h : Valid P Q f J b₀) (q : K[X]) : Valid P Q f J (b₀.move q) := by
  unfold Point.move
  have h₁ : (b₀.p+X^6*q).coeff 1 = b₀.p.coeff 1 := by
    rw [coeff_add,coeff_X_pow_mul',ite_eq_right (by decide),add_zero]
  refine ⟨⟨by simp [h.t.root],h.t.dn,h.t.un,?_,?_,?_,move_bound h.t.bp q,move_bound h.t.bq q,
    move_pair h.t.pair q,?_,?_,?_⟩,move_measure h.res q⟩
  · simp only [h₁]; exact h.t.fork
  · simp only [move_pull,h.t.first,map_mul,map_pow,show translateY q (x K) = x K from subst_x ..]
  · simp only [move_pull,h.t.second,map_mul,map_pow,show translateY q (x K) = x K from subst_x ..]
  · simp only [translateY,localJac_subst_y,h.t.equation,subst_C,map_add,along_dy,add_zero]
    simp [y]
  · intro G j v hj hg hv
    have he := move_index (h.t.read hj hg hv) (by decide) q
    rw [map_mul,← move_pull] at he
    exact he
  · intro hj v hv
    have he := move_index hv (by decide) (-q)
    have hinv (G : Plane K) : translateY (-q) (translateY q G) = G := by
      simpa only [neg_neg] using move_cancel (-q) G
    change AtIndex (translateY (-q) (translateY q b₀.U))
      (translateY (-q) (translateY q b₀.V)) _ _ _ _ at he
    rw [hinv,hinv] at he
    exact h.t.nonzero hj he

end

structure Fitted (P Q R G : Plane K) (f l : K[X]) (J : K)
    (M : Plane K → K[X]) (o : Fin 5 → Point K) : Prop extends Atlas P Q R f l J M o where
  quintic : Quintic G (centres o) (weights o)
  fits : ∀ i, X^81 ∣ atCurve (o i).p G

theorem Atlas.align (h : Atlas P Q R f l J M o) :
    ∃ G o', Fitted P Q R G f l J M o' := by
  obtain ⟨G,g⟩ := h.family.quintic
  have hr (i : Fin 5) : ∃ q : K[X], X^81 ∣ atCurve ((o i).p+X^6*q) G := by
    have ht := FourClusters.at_zero (g.slope i) (by decide)
    rw [eval_mul,eval_C] at ht
    have hn := (mul_ne_zero_iff.mp (ht.trans_ne h.family.mass_ne)).1
    obtain ⟨p,⟨q,hq⟩,hp⟩ := FourClusters.lift_at (by decide) (g.fits i) hn (by decide : 6 ≤ 81)
    exact ⟨q,by rw [← hq,add_sub_cancel]; exact hp⟩
  choose q hq using hr
  let o' (i : Fin 5) := (o i).move (q i)
  have hh : Atlas P Q R f l J M o' := ⟨h.toScene,h.res,h.inj,h.roots,
    fun i => (h.sites i).move _⟩
  refine ⟨G,o',hh,⟨g.monic,g.band,fun i => (pow_dvd_pow _ (by decide : 6 ≤ 81)).trans
    (hq i),?_⟩,hq⟩
  intro i
  have he (j : Fin 5) : Agree 6 (centres o' j) (centres o j) := by
    change X^6 ∣ (o j).p+X^6*q j-(o j).p
    rw [add_sub_cancel_left]; exact dvd_mul_right _ _
  have hw : weights o' = weights o := by ext i : 1; simp [weights,o',Point.move]
  have hm : mass (centres o') (weights o) = mass (centres o) (weights o) := by
    rw [mass,mass,moment,moment,finsetSum_coeff,finsetSum_coeff]
    exact Finset.sum_congr rfl fun j _ => (((he j).pow 4).mul (.refl _)).coeff (by decide)
  rw [hw,hm]
  exact ((FourClusters.congr_curve (he i) _).mul (.refl _)).trans (g.slope i)

end J2.Five400
