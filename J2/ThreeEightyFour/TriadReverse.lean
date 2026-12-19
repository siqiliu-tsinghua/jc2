module

public import J2.ThreeEightyFour.TriadContact
public import J2.Poles.Outward

/-! # Transferring the step eight through the reverse translation -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R S U V : Plane K} {A B f g : K[X]} {a b i j n : ℕ} {z w J : K}

def turn (V : Plane K) (d : ℤ) (P : Plane K) :=
  subst (x K) V (reindex (dir 1 2) d 1 P)

structure Reverse (P Q V : Plane K) (f : K[X]) (J z w : K) : Prop where
  source : Poles.Face 3 4 8 5 16 P Q f J
  root : f.rootMultiplicity w = 5
  p : Top (dir 1 2) P 456
  q : Top (dir 1 2) Q 608
  initial : border V = X+C z
  derivative : MvPolynomial.pderiv 1 V = 1
  degree : (border (turn V 456 P)).natDegree = 48
  grid : Grid (turn V 456 P) 0 3 0
  gap : ∀ t ∈ (turn V 456 P).support, t 1 = 47 → 9 ≤ t 0

namespace Reverse
variable (h : Reverse P Q V f J z w)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem equation :
    localJac 432 576 (turn V 456 P) (turn V 608 Q) =
      MvPolynomial.C (-J)*x K^1011 := by
  let v : Arc K 2 := ⟨1,1,1,V,z,by decide,by decide,by decide,h.initial,h.derivative⟩
  have he := v.chart_jac h.p.bound h.q.bound 24 32
  have hj : localJac 24 32 P Q = MvPolynomial.C J*x K^51 := h.source.equation
  rw [hj,show MvPolynomial.C J*x K^51 = MvPolynomial.monomial (idx 51 0) J by
    rw [monomial_pair,idx_left,idx_right,pow_zero,mul_one]] at he
  change localJac 432 576 (turn V 456 P) (turn V 608 Q) =
    ((-1:ℤ):Plane K) * subst (x K) V
      (reindex (dir 1 2) 1062 1 (MvPolynomial.monomial (idx 51 0) J)) at he
  rw [he,reindex_term,wt_dir,idx_left,idx_right,pow_zero,mul_one]
  change _ * subst (x K) V (MvPolynomial.C J*x K^1011) = _
  simp

theorem starts : Starts (turn V 456 P) 48 := by
  let T := turn V 456 P
  have hd : (border T).natDegree = 48 := h.degree
  have hn : border T ≠ 0 := by intro e; rw [e,natDegree_zero] at hd; omega
  have h₁ : (border T).coeff 47 = 0 := by
    rw [border_coeff]
    by_contra hh
    have hh' := h.gap (idx 0 47) (MvPolynomial.mem_support_iff.mpr hh) (by simp)
    simp at hh'
  have hf : ∃ z : K, (border T).rootMultiplicity z = 48 := by
    by_contra! hno
    obtain ⟨_,z,hz,hv⟩ := outer_alternative (by rw [h.degree]; decide) h.equation
      (neg_ne_zero.mpr h.source.jn) (by decide) (by rw [h.degree]; decide)
      (by rw [h.degree]; exact hno)
    have := order_le_degree (border T) z
    change 0 < (border T).rootMultiplicity z at hz
    change (432:ℤ) ∣ 3*((border T).rootMultiplicity z:ℤ) at hv
    omega
  obtain ⟨z,hz⟩ := hf
  have ht : z = 0 := by
    by_contra hz'
    obtain ⟨u,hu,he⟩ := full_multiplicity hn hd hz
    rw [he] at h₁
    exact coeff_second_power hz' (by decide : 0 < 48) hu h₁
  rw [ht,rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,comp_X] at hz
  exact ⟨hn,hz⟩

theorem steep : Bound (inward 9 1) (turn V 456 P) (-432) := by
  apply reverse_bound h.starts h.grid h.gap h.equation (neg_ne_zero.mpr h.source.jn)
  intro a b ha hb hu hp t
  let v : Arc K 2 := ⟨1,a,b,V,z,by decide,by exact_mod_cast ha,by exact_mod_cast hb,
    h.initial,h.derivative⟩
  have hz : (faceCol v.outer 456 P).rootMultiplicity v.z = 48 :=
    (v.starts h.p).ord.symm.trans h.starts.ord
  have hc := Arc.focus (v := v) (E := 24) h.p (by change (1:ℤ)*24 < 456; decide) (by decide : 0 < 48) hz hp
    (by change 0 < (b:ℤ)*(456-1*24)-a*↑(48:ℕ); omega)
  have hn := pow_ne_zero 3 h.source.monic.ne_zero
  have ht : Tall P 24 5 (f^3) := by
    refine ⟨by decide,by decide,layer_border h.source.first hn _,
      not_full_of_order hn (z := w) ?_ ?_,?_⟩
    · rw [order_pow h.source.monic.ne_zero,h.root]; decide
    · rw [order_pow h.source.monic.ne_zero,h.root,natDegree_pow,h.source.degree]; decide
    · rw [natDegree_pow,h.source.degree]; decide
  have hh := hc.orders_at ht (layer_border h.source.second
    (pow_ne_zero _ h.source.monic.ne_zero) 32) h.source.jn
    (by decide : (↑(51:ℕ):ℤ) = 24+32-5) h.source.equation (by decide)
    (by change (2:ℤ) ≤ 1*5; decide) t
  change (24:ℤ) ∣ 5*((col (front (turn V 456 P) 48 a b)).rootMultiplicity t:ℤ) at hh
  omega

end Reverse

end J2.ThreeEightyFour.Triad
