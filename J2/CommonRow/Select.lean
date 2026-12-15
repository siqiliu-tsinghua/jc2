module

public import J2.CommonRow.Source

/-! # A common correction removing every integral level below the source -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial

variable {K : Type*} [Field K] {P Q T U V W : Plane K}
    {f g h : K[X]} {r s D H d t u n i j k l a b m : ℕ} {z p q J : K}
    {F : ℕ → Plane K → Plane K → Plane K} {c : ℕ}

/-- All integral levels strictly before the source admit a polynomial
correction. This is the two-generator Frobenius bound. -/
theorem weights (hr : 1 < r) (hs : 1 < s) (hco : r.Coprime s) (hk : k < r+s) :
    ∃ u v, k+u*r+v*s = r*s := by
  have h := Nat.add_le_mul hr hs
  obtain ⟨u,v,he⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le r s (r*s-k)
    (by simp [hco.gcd_eq_one]) (by rw [Nat.pred_mul,Nat.mul_pred,Nat.pred_eq_sub_one]; omega)
  exact ⟨u,v,by omega⟩

namespace Column
variable [CharZero K]

theorem adjust {v : ℕ} (h : Column r s D n P Q f)
    (hp : border P = f^r) (hq : border Q = f^s)
    (e : Expansion r s F) (ht : First (F D P Q) (k*D) g)
    (hl : k*D < n) (hw : k+u*r+v*s = r*s) :
    ∃ α : K, g = C α*border (P^u*Q^v) := by
  have hn := pow_ne_zero r h.ne
  have h₁ := layer_border hp hn ((r:ℤ)*D)
  obtain ⟨q,hq'⟩ := h.jac e
  have he := h₁.rel (ht.layer (↑(r*s*D:ℕ))) (hq'.layer _) (by omega)
  have hr := scaled_rel D r (u*r+v*s) (1:K) 1 f
  rw [map_one,one_mul,one_mul,show (↑(u*r+v*s:ℕ):ℤ)*D =
      ↑(r*s*D:ℕ) - ↑(k*D:ℕ) by rw [← hw]; push_cast; ring] at hr
  obtain ⟨α,_,hα⟩ := he.unique hr (by have := h.rp; have := h.dp; positivity) hn ht.ne
    (pow_ne_zero _ h.ne)
  refine ⟨α,?_⟩
  rw [map_mul,map_pow,map_pow,hp,hq,← pow_mul,← pow_mul,← pow_add,
    mul_comm r u,mul_comm s v,hα]

variable [IsAlgClosed K]

/-- Select a common expansion once on the parent. If the index is below
the source, it cannot be a multiple of the parent level. -/
theorem select (h : Column r s D n P Q f) (hr : 1 < r) (hs : 1 < s)
    (hco : r.Coprime s) (hp : border P = f^r) (hq : border Q = f^s) :
    ∃ F i g, Expansion r s F ∧ First (F D P Q) i g ∧ Law D (r*s*D) n f i g ∧
      0 < i ∧ (i < n → ¬ D ∣ i) := by
  classical
  let pred : ℕ → Prop := fun i => ∃ F g, Expansion r s F ∧ First (F D P Q) i g
  have hb := Expansion.base (K := K) (r := r) (s := s)
  obtain ⟨i₀,g₀,h₀⟩ := h.exists_first hb
  have hl := (h.law hb h₀).bound
  let i := Nat.findGreatest pred n
  obtain ⟨F,g,e,ht⟩ := Nat.findGreatest_spec (P := pred) hl ⟨_,_,hb,h₀⟩
  have hi : 0 < i := ht.pos (e.border_zero h.dp hp hq)
  refine ⟨_,_,_,e,ht,h.law e ht,hi,?_⟩
  intro hi' hd
  obtain ⟨k,hk⟩ := hd
  have hk' : i = k*D := hk.trans (mul_comm D k)
  have hk₀ : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hi : 0 < D*k)
  have hn : k*D < n := hk' ▸ (show i < n from hi')
  obtain ⟨u,v,hw⟩ := weights hr hs hco (lt_of_mul_lt_mul_right (hn.trans h.lt) (Nat.zero_le _))
  have ht' : First (F D P Q) (k*D) g := hk' ▸ (show First (F D P Q) i g from ht)
  obtain ⟨α,hα⟩ := h.adjust hp hq e ht' hn hw
  have e' := e.sub hk₀ hw α
  obtain ⟨j,g',hj⟩ := h.exists_first e'
  have hj' : i < j := hk'.trans_lt (ht'.cancel hα hj)
  exact Nat.findGreatest_is_greatest (P := pred) hj' (h.law e' hj).bound ⟨_,_,e',hj⟩

end Column

end J2.CommonRow
