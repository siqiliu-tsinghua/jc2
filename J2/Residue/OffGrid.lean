module

public import J2.Residue.WeightedChild

/-! # Missing residue indices after a ramified change of coordinates -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Cluster

variable {K : Type*} [Field K] {P Q : Plane K} {v : K}
    {a b m n N M i j p q : ℕ}

theorem Value.off_grid (hv : Value P (y K^q*Q^p) m N i v)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hq : Bound (inward a b) Q (-((a:ℤ)*n)))
    (hj : ¬j+(a*q+a*n*p) ≡ a*(m-1) [MOD b]) (ht : a*m+(a*q+a*n*p+M) ≤ b*N) :
    AtIndex (focus a b m P) (y K^q*(focus a b n Q)^p) m M j 0 := by
  obtain ⟨B,R,hw,he,_⟩ := hv
  have h := hw.zoom hm he ha hb hp ht
  have hx : zoom a b (y K^q*Q^p) =
      x K^(a*q+a*n*p)*(y K^q*(focus a b n Q)^p) := by
    rw [← Nat.cast_mul] at hq
    rw [map_mul,map_pow,map_pow,show zoom a b (y K) = x K^a*y K from subst_y _ _,
      zoom_eq hq,mul_pow,mul_pow,← pow_mul,← pow_mul,pow_add,focus,
      ← Nat.cast_mul,mul_mul_mul_comm]
  rw [hx] at h
  obtain ⟨S,hs,hs'⟩ := h.unpad
  refine ⟨_,S,hs,?_⟩
  rw [← entry_pad S j (m-1) (a*q+a*n*p),← hs',entry_zoom_zero _ hb hj]

end J2.Residue
