module

public import J2.CommonRow.Source

/-! # A common correction removing every integral level below the source -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K}
    {f g : K[X]} {r s D u n i k : ℕ} {F : ℕ → Plane K → Plane K → Plane K}

/-- All integral levels strictly before the source admit a polynomial
correction. This is the two-generator Frobenius bound. -/
theorem weights (hr : 1 < r) (hs : 1 < s) (hco : r.Coprime s) (hk : k < r+s) :
    ∃ u v, k+u*r+v*s = r*s := by
  have h := Nat.add_le_mul hr hs
  obtain ⟨u,v,he⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le r s (r*s-k)
    (by simp [hco.gcd_eq_one]) (by rw [Nat.pred_mul,Nat.mul_pred,Nat.pred_eq_sub_one]; omega)
  exact ⟨u,v,by omega⟩

/-- The source starts at a prescribed index. No restriction on its
first coefficient is needed to select the common expansion. -/
structure Normalized (r s D n : ℕ) (P Q : Plane K) (f : K[X]) : Prop where
  rp : 0 < r
  dp : 0 < D
  lt : n < (r+s)*D
  ne : f ≠ 0
  left : border P = f^r
  right : border Q = f^s
  source : ∃ g, First (localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q) n g

variable [CharZero K]

namespace Normalized

variable (h : Normalized r s D n P Q f)
include h

theorem jac (e : Expansion r s F) :
    ∃ q, First (localJac (↑r*↑D) (↑(r*s*D:ℕ)) P (F D P Q)) n q := by
  obtain ⟨g,hg⟩ := h.source
  exact ⟨_,e.leadingJac h.rp h.dp (by rw [h.right];exact pow_ne_zero _ h.ne) hg⟩

theorem exists_first (e : Expansion r s F) : ∃ i g, First (F D P Q) i g := by
  obtain ⟨q,hq⟩ := h.jac e
  exact First.exists_of_ne fun hz => hq.nonzero (by simp [hz,localJac,radial])

theorem bound (e : Expansion r s F) (ht : First (F D P Q) i g) : i ≤ n := by
  obtain ⟨q,hq⟩ := h.jac e
  have h₁ := layer_border h.left (pow_ne_zero _ h.ne) ((r:ℤ)*D)
  have he := (hq.layer 0).top.le (h₁.jac_bound (ht.layer (↑(r*s*D:ℕ))))
  omega

theorem rel (e : Expansion r s F) (ht : First (F D P Q) i g) (hl : i < n) :
    RowRel (↑r*↑D) (↑(r*s*D:ℕ)-i) (f^r) g := by
  obtain ⟨q,hq⟩ := h.jac e
  have h₁ := layer_border h.left (pow_ne_zero _ h.ne) ((r:ℤ)*D)
  exact h₁.rel (ht.layer (↑(r*s*D:ℕ))) (hq.layer _) (by omega)

theorem adjust {v : ℕ}
    (e : Expansion r s F) (ht : First (F D P Q) (k*D) g)
    (hl : k*D < n) (hw : k+u*r+v*s = r*s) :
    ∃ α : K, g = C α*border (P^u*Q^v) := by
  have hn := pow_ne_zero r h.ne
  have he := h.rel e ht hl
  have hr := scaled_rel D r (u*r+v*s) (1:K) 1 f
  rw [map_one,one_mul,one_mul,show (↑(u*r+v*s:ℕ):ℤ)*D =
      ↑(r*s*D:ℕ) - ↑(k*D:ℕ) by rw [← hw]; push_cast; ring] at hr
  obtain ⟨α,_,hα⟩ := he.unique hr (by have := h.rp; have := h.dp; positivity) hn ht.ne
    (pow_ne_zero _ h.ne)
  refine ⟨α,?_⟩
  rw [map_mul,map_pow,map_pow,h.left,h.right,← pow_mul,← pow_mul,← pow_add,
    mul_comm r u,mul_comm s v,hα]

/-- Select a common expansion once on the parent. If the index is below
the source, it cannot be a multiple of the parent level. -/
theorem select (hr : 1 < r) (hs : 1 < s)
    (hco : r.Coprime s) :
    ∃ F i g, Expansion r s F ∧ First (F D P Q) i g ∧
      0 < i ∧ (i < n → ¬ D ∣ i) := by
  classical
  let pred : ℕ → Prop := fun i => ∃ F g, Expansion r s F ∧ First (F D P Q) i g
  have hb := Expansion.base (K := K) (r := r) (s := s)
  obtain ⟨i₀,g₀,h₀⟩ := h.exists_first hb
  have hl := h.bound hb h₀
  let i := Nat.findGreatest pred n
  obtain ⟨F,g,e,ht⟩ := Nat.findGreatest_spec (P := pred) hl ⟨_,_,hb,h₀⟩
  have hi : 0 < i := ht.pos (e.border_zero h.dp h.left h.right)
  refine ⟨_,_,_,e,ht,hi,?_⟩
  intro hi' hd
  obtain ⟨k,hk⟩ := hd
  have hk' : i = k*D := hk.trans (mul_comm D k)
  have hk₀ : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hi : 0 < D*k)
  have hn : k*D < n := hk' ▸ (show i < n from hi')
  obtain ⟨u,v,hw⟩ := weights hr hs hco (lt_of_mul_lt_mul_right (hn.trans h.lt) (Nat.zero_le _))
  have ht' : First (F D P Q) (k*D) g := hk' ▸ (show First (F D P Q) i g from ht)
  obtain ⟨α,hα⟩ := h.adjust e ht' hn hw
  have e' := e.sub hk₀ hw α
  obtain ⟨j,g',hj⟩ := h.exists_first e'
  have hj' : i < j := hk'.trans_lt (ht'.cancel hα hj)
  exact Nat.findGreatest_is_greatest (P := pred) hj' (h.bound e' hj) ⟨_,_,e',hj⟩

/-- A single simple root forces the selected index to reach the source. -/
theorem select_simple {z : K} (hr : 1 < r) (hs : 1 < s)
    (hco : r.Coprime s) (hz : f.rootMultiplicity z = 1) :
    ∃ F g, Expansion r s F ∧ First (F D P Q) n g := by
  obtain ⟨F,i,g,e,ht,_,hn⟩ := h.select hr hs hco
  rcases (h.bound e ht).eq_or_lt with hi|hi
  · exact ⟨_,_,e,hi ▸ ht⟩
  have hr' := h.rp
  have hd := h.dp
  have hp : 0 < (f^r).natDegree := by
    have hh := order_le_degree f z
    rw [natDegree_pow]
    exact Nat.mul_pos hr' (by omega)
  have ho := (h.rel e ht hi).orders (by positivity) (pow_ne_zero _ h.ne) ht.ne hp z
  rw [order_pow h.ne,hz,mul_one] at ho
  have he : (D:ℤ)*g.rootMultiplicity z = ↑(r*s*D:ℕ)-i := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hr'.ne' : (r:ℤ) ≠ 0)
    rw [← mul_assoc,ho,mul_comm]
  exfalso
  apply hn hi
  rw [← Int.natCast_dvd_natCast]
  exact (dvd_sub_right (show (D:ℤ) ∣ ↑(r*s*D:ℕ) by simp)).mp ⟨_,he.symm⟩

end Normalized

variable [IsAlgClosed K]

theorem Column.select (h : Column r s D n P Q f) (hr : 1 < r) (hs : 1 < s)
    (hco : r.Coprime s) (hp : border P = f^r) (hq : border Q = f^s) :
    ∃ F i g, Expansion r s F ∧ First (F D P Q) i g ∧ Law D (r*s*D) n f i g ∧
      0 < i ∧ (i < n → ¬ D ∣ i) := by
  obtain ⟨J,hJ,hj⟩ := h.source
  have hg : Normalized r s D n P Q f :=
    ⟨h.rp,h.dp,h.lt,h.ne,hp,hq,C J,C_ne_zero.mpr hJ,MvPolynomial.C J,
      hj.trans (mul_comm _ _),border_C _⟩
  obtain ⟨F,i,g,e,ht,hi,hd⟩ := hg.select hr hs hco
  exact ⟨_,_,_,e,ht,h.law e ht,hi,hd⟩

end J2.CommonRow
