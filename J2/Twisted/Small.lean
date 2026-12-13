module

public import J2.Twisted.Error

/-! # General positive-part reduction for degrees 2d and 3d -/

@[expose] public section
noncomputable section
namespace J2.Twisted
open MvPolynomial

variable {K : Type*} [Field K] {P Q S T L : Plane K} {d n : ℕ}
  {h m : Polynomial K} {A B D : K}

theorem level (h : MonicY P n) : Level (dir 1 P.totalDegree) P n := by
  intro v hv
  have hh := h.bound _ hv
  rw [wt_axis] at hh
  rw [wt_dir,dir_one,mul_one,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add,Nat.cast_le]
  by_cases he : v 1 = n
  · have hn : (slice P n).coeff (v 0) ≠ 0 := by
      rw [← he,slice_coeff,entry,idx_eta]; exact mem_support_iff.mp hv
    rw [h.top,Polynomial.coeff_one] at hn
    rw [show v 0 = 0 by split at hn <;> simp_all,he,zero_add]
  have ht := degree_mem hv
  rw [degree_pair] at ht
  have hl := Nat.mul_le_mul_right P.totalDegree (show v 1+1 ≤ n by omega)
  rw [Nat.add_mul,one_mul] at hl
  omega

theorem rhs_bound (h m : Polynomial K) (A B D : K) :
    Bound (axis 1) (rhs h m A B D) 2 := by
  rw [rhs,← map_pow]
  exact (((bound_moveY m).pow 2).C_mul _ |>.mono (by decide)).add
    (((along_bound _).mul (((bound_x _ _).C_mul _).add (bound_C _ _))).mono (by decide))

theorem residual (ht : Bound (axis 1) T ((d:ℤ)-1))
    (hr : Bound (axis 1) (T^2-S*L) ((d:ℤ)-1)) (hw : Bound (axis 1) P 0) (hd : 0 < d) :
    Bound (axis 1) ((T+P)^2-S*L) ((d:ℤ)-1) := by
  rw [show (T+P)^2-S*L = T^2-S*L+T*P+T*P+P^2 by ring]
  have hu := (ht.mul hw).mono (show (d:ℤ)-1+0 ≤ d-1 by omega)
  exact ((hr.add hu).add hu).add ((hw.pow 2).mono (by omega))

structure Small (S T L : Plane K) (d : ℕ) (h m : Polynomial K) (A B D : K) : Prop where
  monic : MonicY S d
  next : slice S (d-1) = 0
  ht : Bound (axis 1) T ((d:ℤ)-1)
  hl : Bound (axis 1) L ((d:ℤ)-2)
  hr : Bound (axis 1) (T^2-S*L) ((d:ℤ)-1)
  an : A ≠ 0
  bn : B ≠ 0
  cap : d = 2 → h.natDegree = 2 → m.natDegree ≤ 4
  equation : rhs h m A B D = C (3:K)*(br h 2 3 T L - br h 1 4 S (T^2-S*L))
  mark : Mark h m (S^2+C (2:K)*T) (plus S T L)

variable [CharZero K]

theorem Pair.small (g : Pair P Q d h m A B D) (hh : Simple h) (hd : 2 ≤ d) :
    ∃ S T L, Small S T L d h m A B D := by
  have hp : 0 < d := by omega
  obtain ⟨S,hs,_,hn,hr⟩ := g.left.square_root (level g.left) hp g.center
  let T := C (2:K)⁻¹*(P-S^2)
  have ht : Bound (axis 1) T ((d:ℤ)-1) := hr.C_mul _
  have he : P = S^2+C (2:K)*T := by
    rw [show T = _ from rfl,← mul_assoc,← map_mul,mul_inv_cancel₀ (by norm_num),
      map_one,one_mul,add_sub_cancel]
  obtain ⟨L,hl,hr'⟩ := hs.divide hp (ht.pow 2)
  have hL : Bound (axis 1) L ((d:ℤ)-2) := hl.mono (by omega)
  have hb : Bound (axis 1) (br h 2 3 P Q) (2*(d:ℤ)-2) := by
    rw [g.eqn]; exact (rhs_bound _ _ _ _ _).mono (by omega)
  obtain ⟨c,hc,hb₀⟩ := reduce hp hh g.left g.right he hs ht hL hr' hb
  have hw : Bound (axis 1) (C c*along h^2) 0 := by
    rw [← map_pow]; exact (along_bound _).C_mul _
  refine ⟨S,_,L,hs,hn,ht.add (hw.mono (by omega)),hL,residual ht hr' hw hp,
    g.an,g.bn,g.cap,g.eqn.symm.trans hc,?_⟩
  intro hz
  obtain ⟨h₁,h₂,h₃⟩ := g.mark hz
  have h₄ : border (S^2+C (2:K)*(T+C c*along h^2)) = border P := by
    simp [he,border_along,hz]
  rw [h₄,hb₀ hz]
  simp [Polynomial.derivative_mul,h₁,h₂,h₃]

theorem Raw.small (g : Raw P Q d h) (hh : Simple h) (hd : 2 ≤ d) :
    ∃ (S T L : Plane K) (m : Polynomial K) (A B D : K), Small S T L d h m A B D := by
  obtain ⟨U,V,m,A,B,D,g'⟩ := g.pair (by omega) hh.ne
  obtain ⟨S,T,L,hs⟩ := g'.small hh hd
  exact ⟨S,T,L,m,A,B,D,hs⟩

end J2.Twisted
