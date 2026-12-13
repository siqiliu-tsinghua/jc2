module

public import J2.Poles.Descent

/-! # The three open slope intervals at height four times the step -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Poles
open Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P : Plane K} {E m p γ : ℕ} {w : Weight}

namespace OuterWitness

variable (h : OuterWitness P m E γ) (hm : m = 4*E)
include h hm

theorem between_four (hp : 1 ≤ p) (hp' : p ≤ 3) (hy : 0 < w 1)
    (hx : p*w 1 < w 0) (hu : w 0 < (p+1)*w 1) (hb : Level w P m) :
    MonoRow w P m := by
  have he : 0 < (E:ℤ) := by exact_mod_cast h.ep
  have hx' : w 1 < w 0 := (le_mul_of_one_le_left hy.le (by omega)).trans_lt hx
  have hv : w 0*E < m*w 1 := by
    have h₁ : w 0 < 4*w 1 := hu.trans_le (mul_le_mul_of_nonneg_right (by omega) hy.le)
    rw [hm,Nat.cast_mul,Nat.cast_ofNat]
    linear_combination (E:ℤ)*h₁
  have hγ : w 1 ≤ γ*w 0 := hx'.le.trans
    (le_mul_of_one_le_left (by omega) (by have := h.scale; omega))
  obtain ⟨z,k,_,hk,hdiv,hz,ht,_⟩ := h.witness (by omega) hy hv hγ hb
  have hd := hb.faceCol_degree h.vertex (by omega) hy
  have hh := top_of_mem hb h.vertex (by simp [wt_idx])
  have hn := hh.faceCol_ne (by omega)
  have hs : Gaps (p+2) (faceCol w (m*w 1) P) := between hy hx hu hp
  have hlt : (m:ℤ) < k+(p+1)*E := by
    apply lt_of_mul_lt_mul_right _ hy.le
    linear_combination ht + (E:ℤ)*hu
  have hle : m < k+(p+1)*E := by exact_mod_cast hlt
  obtain ⟨q,hq⟩ := hdiv
  have hge : (4-p)*E ≤ k := by
    rw [hq,mul_comm E]
    apply Nat.mul_le_mul_right
    rw [hm,hq,mul_comm E,← Nat.add_mul] at hle
    have := Nat.lt_of_mul_lt_mul_right hle
    omega
  have h₀ : z = 0 := by
    by_contra hz'
    have hh' := hs.order_bound hz'
    rw [hd,hz] at hh'
    interval_cases p <;> norm_num at hge hh' <;> omega
  subst z
  have hfull : k = m := by
    by_contra hn'
    obtain ⟨t,_,hp'',hl⟩ := hs.order_at_zero hn (by rw [hz,hd]; omega)
    have hv' := Nat.le_of_dvd hp'' (h.orders hy (by omega) hv hh t)
    rw [hd,hz] at hl
    have := Nat.mul_le_mul_left (p+2) hv'
    rw [Nat.add_mul] at hle
    rw [Nat.add_mul] at this
    omega
  have hc : PureCorner w P 0 m 0 := by
    have hrow : PureRow w P m 0 := full_multiplicity hn hd (hz.trans hfull)
    simpa [PureCorner,PureRow,wt_idx] using hrow
  simpa [MonoCorner,MonoRow,wt_idx] using pure_corner_zero (by omega) hc

theorem jump_four (hp : 1 ≤ p) (hp' : p ≤ 3) (hb : Level (dir p 1) P m)
    (hg : MonoRow (dir p 1) P m) : Level (dir (p+1) 1) P m := by
  have ht := (hg.top (dir (p+1) 1)).bound
  rw [wt_idx,Nat.cast_zero,zero_mul,zero_add] at ht
  by_contra he
  obtain ⟨u,t,hu',ht',hl,d,hd,hlt⟩ := hb.next ht he
  let v := blend (dir p 1) (dir (p+1) 1) u t
  have hx : v 0 = u*p+t*(p+1) := by simp [v,blend]
  have hy : v 1 = u+t := by simp [v,blend]
  have hv : 0 < v 1 := by omega
  have hv' : p*v 1 < v 0 := by rw [hx,hy]; linear_combination ht'
  have hv'' : v 0 < (p+1)*v 1 := by rw [hx,hy]; linear_combination hu'
  rw [show u*(↑m*dir p 1 1)+t*(↑m*dir (p+1) 1 1) =
      ↑m*v 1 by rw [hy]; simp; ring] at hl hd
  have hf := h.between_four hm hp hp' hv hv' hv'' hl
  rw [hf.eq hd,wt_idx,Nat.cast_zero,zero_mul,zero_add] at hlt
  exact lt_irrefl _ hlt

end OuterWitness
end J2.Poles
