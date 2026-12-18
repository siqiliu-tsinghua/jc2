module

public import J2.Twenty345.Link
public import J2.Twenty345.Seven.Cluster

/-! # Transporting the second affine factor through a change of scale -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Seven
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B U E : Polynomial A} {r : A}

structure Align (s : Finset ι) (x : ι → A) (m : ι → ℕ) (B U : Polynomial A) : Prop where
  primitive : U.map (residue A) ≠ 0
  eqn : ∃ H : Polynomial A, ConstantUnit H ∧ ∀ i ∈ fibre s m 3, ∀ j ∈ fibre s m 3,
    ((part s x m 0).eval (x i)*H.eval (x i))*(B.eval (x j)^5*U.eval (x j)) =
      ((part s x m 0).eval (x j)*H.eval (x j))*(B.eval (x i)^5*U.eval (x i))

theorem scale_part {R : Type*} [CommRing R] {w q : ι → R} {e f : R}
    (hs : ∀ j ∈ s, w j = e+f*q j) (hi : i ∈ s) :
    (part s w m 0).eval (w i) = f^num s m 0*(part s q m 0).eval (q i) := by
  have he := congrArg (eval (q i)) (sites_affine (fibre s m 0) w q e f
    (fun j hj => hs j (mem_fibre.mp hj).1))
  rw [eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X,← hs i hi,eval_mul,eval_C] at he
  exact he

theorem Align.down (h : Align s x m B U) (ht : t = fibre s (red x) z)
    (f : Zoom t x y a d) (hc : 0 < num t m 3) (l : Lifted B E a d r) :
    ∃ V, V.natDegree = U.natDegree ∧ Align t y m E V := by
  have hn : blow U a d ≠ 0 := by
    have hu : U ≠ 0 := fun he => h.primitive (by rw [he,Polynomial.map_zero])
    intro hz
    have hd := blow_degree U a f.ne
    rw [hz,natDegree_zero] at hd
    have hh := eq_C_of_natDegree_eq_zero hd.symm
    rw [blow,hh,C_comp] at hz
    exact hu (hh.trans hz)
  obtain ⟨c,V,hc',hV,he⟩ := content_factor hn
  have p : Lifted U V a d c := ⟨hc',he⟩
  obtain ⟨H,hH,hv⟩ := h.eqn
  have hs : t ⊆ s := ht.symm ▸ fibre_sub _ _ _
  have h₀ : fibre t m 0 ⊆ fibre s m 0 := by
    intro j hj
    exact mem_fibre.mpr ⟨hs (mem_fibre.mp hj).1,(mem_fibre.mp hj).2⟩
  let D := sites (fibre s m 0 \ fibre t m 0) x
  let W := blow (D*H) a d
  have hu : ConstantUnit W := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hc
    have ha := f.center (mem_fibre.mp hi).1
    have hd : IsUnit (D.eval a) := by
      unfold D
      rw [sites,eval_prod,IsUnit.prod_iff]
      intro j hj
      obtain ⟨hj,hj'⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨hj,hm⟩ := mem_fibre.mp hj
      rw [eval_sub,eval_X,eval_C,← residue_ne_zero_iff_isUnit,map_sub,sub_ne_zero]
      intro hh
      apply hj'
      exact mem_fibre.mpr ⟨ht.symm ▸ mem_fibre.mpr ⟨hj,hh.symm.trans
        (ha.symm.trans (mem_fibre.mp (ht ▸ (mem_fibre.mp hi).1 : i ∈ fibre s (red x) z)).2)⟩,hm⟩
    refine ⟨_,?_,map_blow (D*H) a f.small⟩
    rw [eval_map_apply,eval_mul,residue_ne_zero_iff_isUnit]
    exact hd.mul (hH.unit _)
  refine ⟨V,p.degree f.ne,hV,W,hu,?_⟩
  have hw (j : ι) (hj : j ∈ t) :
      (part s x m 0).eval (x j)*H.eval (x j) = d^num t m 0*((part t y m 0).eval (y j)*W.eval (y j)) := by
    have hd : part s x m 0 = D*part t x m 0 := (sites_sdiff _ h₀).symm
    unfold W
    rw [hd,eval_mul,scale_part f.scale hj,eval_blow,← f.scale j hj,eval_mul]
    ring
  have sub : fibre t m 3 ⊆ fibre s m 3 := fun j hj =>
    mem_fibre.mpr ⟨hs (mem_fibre.mp hj).1,(mem_fibre.mp hj).2⟩
  intro i hi j hj
  specialize hv i (sub hi) j (sub hj)
  have hi' := (mem_fibre.mp hi).1
  have hj' := (mem_fibre.mp hj).1
  rw [hw i hi',hw j hj',l.value f hi',l.value f hj',p.value f hi',p.value f hj'] at hv
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (num t m 0) f.ne)
    (mul_ne_zero (pow_ne_zero 5 l.ne) p.ne))
  linear_combination hv

end J2.Twenty345.Seven
