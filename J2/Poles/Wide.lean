module

public import J2.Poles.Diagonal

/-! # The outer sector when its height is at least five times the step

If the slope lies in [p,p+1), the pole sees at least N-p steps.
Away from the diagonal and the last strip it must be at zero since
the gaps would require strictly more than N steps at a nonzero root.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Poles.OuterWitness
open Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P : Plane K}
  {m n E γ p g : ℕ} {w : Weight}

theorem crowded {q : ℕ} (hn : 4 ≤ n) (hp : p < n) (hq : n+1 ≤ q+p)
    (hg : p ≤ g) (h₂ : 2 ≤ g) : n+1 < g*q := by
  have hq' : 2 ≤ q := by omega
  have hg' : 5 ≤ q+g := by omega
  have h₃ : q+g < g*q := by
    rcases (show 3 ≤ q ∨ 3 ≤ g by omega) with h|h
    · nlinarith [Nat.mul_le_mul (show 1 ≤ g-1 by omega) (show 2 ≤ q-1 by omega)]
    · nlinarith
  omega

variable (h : OuterWitness P m E γ) (hn : 4 ≤ n) (hm : m = n*E+E)
include h hn hm

omit [CharZero K] [IsAlgClosed K] hn in
theorem height (hx : w 0 < (n+1)*w 1) :
    w 0 * E < (m:ℤ) * w 1 := by
  have he : 0 < (E:ℤ) := Nat.cast_pos.mpr h.ep
  rw [hm,Nat.cast_add,Nat.cast_mul]
  linear_combination (E:ℤ)*hx

theorem strip (hy : 0 < w 1) (hx : w 1 < w 0)
    (hp : p < n) (hu : w 0 < (p+1)*w 1) (hg : p ≤ g) (h₂ : 2 ≤ g)
    (hg' : g = p → w 0 = p*w 1)
    (hb : Level w P m) (hs : Gaps g (faceCol w (m*w 1) P)) :
    MonoRow w P m ∨ (g = p ∧
      Bound (inward 1 1) (center 0 (reindex w (m*w 1) 1 P)) (-((m:ℤ)-p*E))) := by
  have he := h.ep
  have hv := h.height hm (hu.trans_le (mul_le_mul_of_nonneg_right (by omega) hy.le))
  have hγ : w 1 ≤ γ*w 0 := hx.le.trans (le_mul_of_one_le_left (by omega) (by have := h.scale; omega))
  obtain ⟨z,k,hk,hk',⟨q,hq⟩,hz,ht,hr⟩ := h.witness (by omega) hy hv hγ hb
  have hd := hb.faceCol_degree h.vertex (by omega) hy
  have hh := top_of_mem hb h.vertex (by simp [wt_idx])
  have hq' : n+1 ≤ q+p := by
    have hh' : (m:ℤ) < (k:ℤ)+(p+1)*E := by
      apply lt_of_mul_lt_mul_right _ hy.le
      linear_combination ht + (E:ℤ)*hu
    have h₁ : (n+1)*E < (q+(p+1))*E := by
      rw [Nat.add_mul,one_mul,Nat.add_mul q,mul_comm q,← hm,← hq]
      exact_mod_cast hh'
    have := Nat.lt_of_mul_lt_mul_right h₁
    omega
  have hz' : z = 0 := by
    by_contra hne
    have hle := hs.order_bound hne
    rw [hz,hd,hq,hm,← Nat.succ_mul,mul_comm E,← mul_assoc] at hle
    exact (Nat.not_lt_of_le (Nat.le_of_mul_le_mul_right hle he)) (crowded hn hp hq' hg h₂)
  subst z
  rcases hk'.eq_or_lt with rfl|hl
  · left
    have hpure : PureRow w P _ 0 := full_multiplicity (hh.faceCol_ne (by omega)) hd hz
    have hc : PureCorner w P 0 k 0 := by simpa [PureCorner,PureRow,wt_idx] using hpure
    simpa [MonoCorner,MonoRow,wt_idx] using hc.trivial (by omega)
      (fun hdiv => by have := Int.le_of_dvd hy hdiv; omega) (by omega)
  obtain ⟨u,_,hv',hspan⟩ := hs.order_at_zero (hh.faceCol_ne (by omega))
    (by rw [hz,hd]; exact hl)
  have hv'' := Nat.le_of_dvd hv' (h.orders hy (by omega) hv hh u)
  rw [hz,hd] at hspan
  have hle := (Nat.add_le_add_left (Nat.mul_le_mul_left g hv'') k).trans hspan
  have hge : m ≤ k+p*E := by
    rw [hm,hq,mul_comm E,← Nat.succ_mul,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hq'
  have hgp : g = p := le_antisymm (Nat.le_of_mul_le_mul_right (by omega : g*E ≤ p*E) he) hg
  subst g
  have heq : (m:ℤ) = k+p*E := by exact_mod_cast (show m = k+p*E by omega)
  right
  refine ⟨rfl,?_⟩
  rw [show (m:ℤ)-p*E = k by omega]
  apply hr
  rw [heq,hg' rfl]
  ring

end J2.Poles.OuterWitness
