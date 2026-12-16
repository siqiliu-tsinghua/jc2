module

public import J2.Octuple.Local

/-! # Splitting off the two heavy positions through the fifth residue -/

@[expose] public section
noncomputable section
namespace J2.Octuple
open Polynomial Residue Poles Eightfold Minors Hankel

variable {K : Type*} [Field K] {P Q G D U : Plane K} {f g : K[X]}
    {j k l m n : ℕ} {J z w : K} {μ : ℕ → K}

private theorem remove (h : Read P U D (16+m) 30 g)
    (hz : (border D).rootMultiplicity z = 16) (hm : 0 < m) :
    ∃ A B a b, Read P U A 16 30 a ∧ Read P U B m 30 b ∧
      border A = (X-C z)^16 ∧ border D = (X-C z)^16*border B ∧
      (border B).eval z ≠ 0 ∧ X^30 ∣ g-(a+b) := by
  obtain ⟨R,hR,_⟩ := id h
  have hd := hR.monic.border_degree
  have hb := hR.monic.border_monic
  obtain ⟨p,hp,hz'⟩ := order_factor hb.ne_zero z
  rw [hz] at hp
  have hf := (monic_X_sub_C z).pow 16
  rw [hp] at hb hd
  have hm' := hf.of_mul_monic_left hb
  rw [hf.natDegree_mul hm',natDegree_pow,natDegree_X_sub_C] at hd
  obtain ⟨A,B,a,b,ha,hb,hA,hB,he⟩ := h.split (by decide) hm hf (by simp) hm' (by omega)
    hp (coprime_linear hz').pow_left (by decide)
  exact ⟨A,B,a,b,ha,hb,hA,by rwa [hB],by rwa [hB],he⟩

structure Pair (P Q : Plane K) (m : ℕ) (z w : K) : Prop where
  size : 32 < m
  ne : z ≠ w
  left : (border P).rootMultiplicity z = 16
  right : (border P).rootMultiplicity w = 16
  rest : ∀ r, r ≠ z → r ≠ w → (border P).rootMultiplicity r ≤ 2
  source : Source P Q 6 9 2

namespace Pair

theorem symm (h : Pair P Q m z w) : Pair P Q m w z :=
  ⟨h.size,h.ne.symm,h.right,h.left,fun r h₁ h₂ => h.rest r h₂ h₁,h.source⟩

variable [CharZero K] [IsAlgClosed K]

theorem light (h : Pair P Q m z w) (t : Read P (G*Q) D n 30 g) (hn : 0 < n)
    (hz : (border D).eval z ≠ 0) (hw : (border D).eval w ≠ 0) :
    X^6 ∣ g := by
  obtain ⟨R,tr,rfl⟩ := t
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [slice_coeff]
  by_contra he
  obtain ⟨r,k,B,S,hk,_,hr,hp,hs,hb,hg⟩ := tr.local_pole hn (by omega : i < 30) he
  have h₁ : r ≠ z := by rintro rfl; rw [rootMultiplicity_eq_zero hz] at hr; omega
  have h₂ : r ≠ w := by rintro rfl; rw [rootMultiplicity_eq_zero hw] at hr; omega
  have hl := h.rest r h₁ h₂
  have hw := hs.power_weight hk hb (by omega : i+2*6 < 30) hg
    ((h.source.multiple G).centered r) (by omega)
  rw [hp] at hl
  interval_cases k <;> omega

theorem decompose (h : Pair P Q m z w) (t : Read P (G*Q) U m 30 g)
    (hu : border U = border P) :
    ∃ A B a b, Read P (G*Q) A 16 30 a ∧ Read P (G*Q) B 16 30 b ∧
      border A = (X-C z)^16 ∧ border B = (X-C w)^16 ∧ X^6 ∣ g-(a+b) := by
  have hm := h.size
  obtain ⟨k,hk,e⟩ : ∃ k, 0 < k ∧ m = 16+(16+k) := ⟨m-32,by omega,by omega⟩
  rw [e] at t
  obtain ⟨A,D,a,d,ha,hd,he,he',hz,ht⟩ := remove t (by rw [hu]; exact h.left) (by omega)
  have hw := h.right
  rw [← hu,he',rootMultiplicity_mul (by rw [← he']; obtain ⟨_,hp,_⟩ := t; exact hp.monic.border_ne),
    rootMultiplicity_eq_zero (by simp [sub_ne_zero.mpr h.ne.symm]),zero_add] at hw
  obtain ⟨B,U,b,u,hb,hu,hB,hD,hw',ht'⟩ := remove hd hw hk
  rw [hD,eval_mul] at hz
  have hl := h.light hu hk (right_ne_zero_of_mul hz) hw'
  have l : (X : K[X])^6 ∣ X^30 := pow_dvd_pow _ (by decide)
  refine ⟨A,B,a,b,ha,hb,he,hB,?_⟩
  rw [show g-(a+b) = (g-(a+d))+(d-(b+u))+u by ring]
  exact dvd_add (dvd_add (l.trans ht) (l.trans ht')) hl

end Pair

end J2.Octuple
