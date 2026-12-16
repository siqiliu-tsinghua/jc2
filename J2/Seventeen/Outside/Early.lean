module

public import J2.Seventeen.Outside.Local

/-! # The integral-pole obstruction before unit depth -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {J z : K}
    {a b i j k γ : ℕ} {w : Weight}

variable {E c u v step : ℕ}

/-- A proper separation before one unit of depth. The mass `l` may
lie either at zero or on a nonzero orbit of length `v`. -/
structure Early (E c k u v step : ℕ) : Prop where
  pos : 0 < u
  below : u < v
  cop : u.Coprime v
  height : u*k < v*E
  size : step*v ≤ k
  pole : ∃ l : ℕ, 0 < l ∧ l < k ∧ step ∣ l ∧ (step*v+l ≤ k ∨ v*l ≤ k) ∧
    v*E-u*k ∣ (v*c+u)*l

namespace Cluster
variable [CharZero K] [IsAlgClosed K] (h : Cluster P E c k step)
include h

theorem split (hu : 0 < u) (hv : u < v) (hc : u.Coprime v) (he : u*k < v*E)
    (hp : Bound (inward u v) P (-((u:ℤ)*k))) (hw : Wide (front P k u v)) :
    Early E c k u v step ∧ ∀ w : K,
      let l := (border (reindex (inward u v) (-((u:ℤ)*k)) 1 P)).rootMultiplicity w
      l < k ∧ (step*v+l ≤ k ∨ v*l ≤ k) := by
  have hb := hu.trans hv
  have hs : J2.Split P P (front P k u v) 1 1 k u v := by
    refine ⟨hw.ne,homogeneous_face _ _ _,hw,h.start.front_height hu v,1,1,
      one_ne_zero,one_ne_zero,?_⟩
    simp
  let f := col (front P k u v)
  have hd : f.natDegree = k := hs.degree hb
  have hf : ∀ z : K, f.rootMultiplicity z < k := by
    intro z
    apply lt_of_le_of_ne ((order_le_degree _ z).trans_eq hd)
    intro hz
    have := hs.integer hb hc h.positive hz
    omega
  have hg : Gaps v f := hs.column_gaps hc
  have ho (z : K) : step ∣ f.rootMultiplicity z := h.orders hu hv he hp z
  obtain ⟨t,_,ht,hm⟩ := hg.order_at_zero (hs.col_ne hb) ((hf _).trans_eq hd.symm)
  have hm' : step*v+f.rootMultiplicity 0 ≤ k := by
    have := Nat.mul_le_mul_left v (Nat.le_of_dvd ht (ho t))
    rw [hd] at hm
    rw [mul_comm step]
    omega
  refine ⟨⟨hu,hv,hc,he,by omega,?_⟩,?_⟩
  · obtain ⟨Q,F,n,J,hj,hn,hq⟩ := h.source
    have hl := layer_of_top (h.start.top hp) E
    have hE : 0 < (v:ℤ)*E+ -((u:ℤ)*k) := by
      have : (u:ℤ)*k < v*(E:ℤ) := by exact_mod_cast he
      omega
    have hL : (v:ℤ)*(↑E+F-n) < u := by
      rw [show (E:ℤ)+F-n = -(c:ℤ) by omega, mul_neg]
      have : 0 ≤ (v:ℤ)*c := by positivity
      omega
    obtain ⟨N,D,hneg,_⟩ := hl.negative (by omega) hE (h.positive.trans_eq hd.symm) hj hq hL
    obtain ⟨z,hz,hdiv⟩ := hneg.integral (fun z => (hf z).trans_eq hd.symm |>.ne)
    have h₁ : ((v:ℤ)*E+ -((u:ℤ)*k)).toNat = v*E-u*k := by
      rw [← sub_eq_add_neg,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_sub he.le,Int.toNat_natCast]
    have h₂ : ((u:ℤ)-v*(↑E+F-n)).toNat = v*c+u := by
      rw [show (E:ℤ)+F-n = -(c:ℤ) by omega,mul_neg,sub_neg_eq_add,add_comm,
        ← Nat.cast_mul,← Nat.cast_add,Int.toNat_natCast]
    rw [h₁,h₂] at hdiv
    refine ⟨f.rootMultiplicity z,hz,hf _,ho _,?_,hdiv⟩
    by_cases he' : z = 0
    · exact Or.inl (he' ▸ hm')
    exact Or.inr ((hg.order_bound he').trans_eq hd)
  rw [hp.border_reindex]
  intro w
  refine ⟨hf w,?_⟩
  by_cases he' : w = 0
  · subst w
    exact Or.inl hm'
  exact Or.inr ((hg.order_bound he').trans_eq hd)

theorem at_depth_bound {d : ℕ} (hd : 0 < d) (hr : k ≤ d*E) :
    Bound (inward 1 d) P (-((1:ℤ)*k)) ∨
      ∃ u v : ℕ, Early E c k u v step ∧ d*u < v ∧
        Bound (inward u v) P (-((u:ℤ)*k)) ∧
        ∀ w : K, let l := (border (reindex (inward u v) (-((u:ℤ)*k)) 1 P)).rootMultiplicity w
          l < k ∧ (step*v+l ≤ k ∨ v*l ≤ k) := by
  have hk := h.positive
  have he : 0 < E := Nat.pos_of_mul_pos_left (hk.trans_le hr)
  obtain ⟨u,v,hu,hv,hL,hp,ho⟩ := slope h.start hk he
  rcases le_or_gt v (d*u) with hle|hlt
  · exact Or.inl (weaken (u := 1) (v := d) hp hv (by omega))
  have hv' : u < v := (Nat.le_mul_of_pos_left u hd).trans_lt hlt
  have hh : u*k < v*E := by
    refine (Nat.mul_le_mul_left _ hr).trans_lt ?_
    rw [mul_left_comm,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hlt he
  obtain ⟨hco,hw⟩ := ho hh
  obtain ⟨hh',hs⟩ := h.split hu hv' hco hh hp hw
  exact Or.inr ⟨u,v,hh',hlt,hp,hs⟩

theorem at_depth {d : ℕ} (hd : 0 < d) (hr : k ≤ d*E) :
    Bound (inward 1 d) P (-((1:ℤ)*k)) ∨
      ∃ u v : ℕ, Early E c k u v step ∧ d*u < v ∧
        Bound (inward u v) P (-((u:ℤ)*k)) ∧
        ∀ w : K, (border (reindex (inward u v) (-((u:ℤ)*k)) 1 P)).rootMultiplicity w ≠ k := by
  rcases h.at_depth_bound hd hr with hx|⟨u,v,hv,he,hp,hw⟩
  · exact Or.inl hx
  exact Or.inr ⟨u,v,hv,he,hp,fun w => (hw w).1.ne⟩

end Cluster

end J2.Seventeen
