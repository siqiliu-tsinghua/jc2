module

public import J2.Residue.WeightCongr
public import J2.Residue.WeightedChild

/-! # Reading and removing a unit multiplier at the first surviving residue index -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q U V G : Plane K} {α β v z : K}
    {a b r s c k i j m n N M : ℕ}

theorem Shifts.weighted (path : Shifts r s c k P Q U V) (hv : Value P (G*Q) m N i v)
    (hm : 0 < m) : ∃ W, border W = border G ∧ Value U (W*V) m N i v := by
  induction path with
  | refl => exact ⟨G,rfl,hv⟩
  | @push U V H a z _ t _ _ _ ih =>
    obtain ⟨W,hw,hv⟩ := ih
    refine ⟨subst (x K) (shiftY a z) W,?_,?_⟩
    · rw [border_subst]
      simp [shiftY,t.ap.ne',hw]
    rw [← map_mul]
    exact hv.shift hm t.ap z

namespace Residue

theorem AtIndex.scale (h : AtIndex P Q m N i v) (ha : α ≠ 0) (β : K) :
    AtIndex (MvPolynomial.C α*P) (MvPolynomial.C β*Q) m N i (β/α*v) := by
  obtain ⟨B,R,hp,he⟩ := h
  have ht := hp.scale 1 (one_ne_zero : (1:K) ≠ 0) ha β
  have hr : entry (dilate 1 1 (β/(α*(1:K)^m)) R) i (m-1) = β/α*v := by
    rw [entry_dilate,he]; simp
  simpa only [dilate,map_one,one_mul,subst_id] using
    (show AtIndex (dilate 1 1 α P) (dilate 1 1 β Q) m N i (β/α*v) from ⟨_,_,ht,hr⟩)

/-- At a first index common to all polynomial multipliers, one may
discard any multiplier that is a nonzero constant on the border. -/
theorem AtIndex.discard (h : AtIndex P (G*Q) m N (i+1) 0)
    (hm : 0 < m) (hi : i+1 < N) (hp : (border P).Monic) (hd : (border P).natDegree = m)
    (hz : z ≠ 0) (hg : border G = C z)
    (h₀ : ∀ {T : Plane K} {w : K}, AtIndex P (T*Q) m N i w → w = 0) :
    AtIndex P Q m N (i+1) 0 := by
  obtain ⟨B,R,hr,he⟩ := h
  obtain ⟨D,S,hs,hs'⟩ := prepared hp hd hm (by omega : 0 < N) Q
  have hh : Piece P (1*Q) D S m N := by simpa
  have ht := hr.weight_congr hh hm hi hp hd
    (hr.border_of_degree (by omega) hp hd one_ne_zero (by simp)) hs'
    (c := z) (by simp [hg]) (fun _ _ _ hw => h₀ ⟨_,_,hw,rfl⟩)
  exact ⟨_,_,hs,(mul_eq_zero.mp (ht.symm.trans he)).resolve_left hz⟩

theorem Value.focus_weight (h : Value P (G*Q) m N i v) (hm : 0 < m)
    (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hq : Bound (inward a b) Q (-((a:ℤ)*n)))
    (hα : α ≠ 0) (β : K)
    (hj : j+a*n = b*i+a*(m-1)) (ht : a*m+(a*n+M) ≤ b*N) :
    AtIndex (MvPolynomial.C α*focus a b m P)
      (zoom a b G*(MvPolynomial.C β*focus a b n Q)) m M j (β/α*v) := by
  rw [mul_left_comm]
  refine (h.zoom_to hm ha hb hp (n := a*n) ?_ hj ht).scale hα _
  rw [← Nat.cast_mul] at hq
  rw [map_mul,zoom_eq hq,focus,← Nat.cast_mul,mul_left_comm]

end Residue

end J2
