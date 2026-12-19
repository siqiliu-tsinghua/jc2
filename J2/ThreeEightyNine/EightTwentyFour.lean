module

public import J2.ThreeEightyNine.EightRead
import J2.Poles.OuterClock
import J2.Moment.FactorWeight
import J2.Residue.SwitchedDelay

/-! # A split of an exterior root of order twenty-four below slope one -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ}

namespace Three

theorem outer_pair (g : Three P Q R T f J 2 n) (z : K) :
    ∃ (V : Plane K) (d : K), d ≠ 0 ∧ localJac 54 81 (center z
      (reindex (dir 2 1) 66 1 P)) V = MvPolynomial.C d * x K^138 := by
  have ht : Top (dir 2 1) P 66 := top_of_mem
    (by simpa [Level] using g.split.level) g.toBoard.orders.2.vertex (by simp [wt_idx])
  have hq : Q ≠ 0 := by
    intro he
    have hf := g.second
    rw [he,map_zero] at hf
    exact (pow_ne_zero _ g.monic.ne_zero) hf.symm
  obtain ⟨t,hb⟩ := top_exists (dir 2 1) hq
  have he := g.toBoard.orders.1 (by decide) (by decide) ht hb
  norm_num at he
  obtain rfl : t = 99 := by omega
  have hp := ht.bound
  have hq' := hb.bound
  have hdir : dir 2 1 = inward (-1) (-2) := by funext i; simp [inward]
  rw [hdir] at hp hq'
  have hj := inward_source hp hq' g.equation
  rw [← hdir] at hj
  norm_num at hj
  refine ⟨center z (reindex (dir 2 1) 99 1 Q),-2*J,mul_ne_zero (by norm_num) g.jn,?_⟩
  rw [center,localJac_subst_y]
  simp [hj,y]

omit [CharZero K] [IsAlgClosed K] in
private theorem spacing {H : Plane K} {a b : ℕ} (h : J2.Split P P H 1 1 24 a b)
    (hc : Nat.Coprime a b) : Gaps b (col H) := by
  intro i j hi hj hij
  obtain ⟨u,hu,hu'⟩ := profile_hit (i := 1) hi
  obtain ⟨v,hv,hv'⟩ := profile_hit (i := 1) hj
  have h₁ := h.shape hu
  have h₂ := h.shape hv
  rw [hu'] at h₁
  rw [hv'] at h₂
  have hd : b ∣ a*(j-i) := by
    rw [Nat.mul_sub,show a*j-a*i = b*u 0-b*v 0 by omega,← Nat.mul_sub]
    exact dvd_mul_right _ _
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) (hc.symm.dvd_of_dvd_mul_left hd)
  omega

private theorem arith {a b k : ℕ} (ha : 0 < a) (hb : a < b)
    (hk : 19 ≤ k) (hu : k+b ≤ 24)
    (hd : (b:ℤ)*54-a*24 ∣ (b*3+(a:ℤ))*k) : False := by
  have test : ∀ u v : Fin 6, ∀ t : Fin 25,
      0 < u.val → u.val < v.val → 19 ≤ t.val → t.val+v.val ≤ 24 →
      ¬ ((v.val:ℤ)*54-u.val*24 ∣ (v.val*3+(u.val:ℤ))*t.val) := by
    decide +kernel
  exact test ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ ha hb hk hu hd

private theorem small {a b : ℕ} {V : Plane K} {d : K} (hd : d ≠ 0)
    (hj : localJac 54 81 P V = MvPolynomial.C d * x K^138)
    (hs : Starts P 24) (ha : 0 < a) (hl : a < b) (hc : Nat.Coprime a b)
    (hw : Wide (front P 24 a b)) (hp : Bound (inward a b) P (-((a:ℤ)*24))) (z : K) :
    (border (reindex (inward a b) (-((a:ℤ)*24)) 1 P)).rootMultiplicity z ≤ 18 := by
  have hb : 0 < b := by omega
  have hh : J2.Split P P (front P 24 a b) 1 1 24 a b := by
    refine ⟨hw.ne,homogeneous_face _ _ _,hw,hs.front_height ha b,1,1,one_ne_zero,one_ne_zero,?_⟩
    simp
  let U := reindex (inward a b) (-((a:ℤ)*24)) 1 P
  have he : border U = col (front P 24 a b) := hp.border_reindex 1
  have hdeg : (border U).natDegree = 24 := by rw [he]; exact hh.degree hb
  have hg : Gaps b (border U) := by rw [he]; exact spacing hh hc
  have ht (u : K) : (border U).rootMultiplicity u ≠ (border U).natDegree := by
    rw [hdeg]
    intro hu
    have := integer_of_full hs (by decide) ha hb hc hw hp hu
    omega
  change (border U).rootMultiplicity z ≤ 18
  have hf : border U ≠ 0 := by rw [he]; exact hh.col_ne hb
  have hz : (border U).rootMultiplicity 0 < (border U).natDegree :=
    lt_of_le_of_ne (order_le_degree _ _) (ht 0)
  obtain ⟨u,_,hu,hm⟩ := hg.order_at_zero hf hz
  have := Nat.le_mul_of_pos_right b hu
  by_contra! hn
  have h₀ : z = 0 := by
    by_contra hh'
    have := (Nat.mul_le_mul_right _ (show 2 ≤ b by omega)).trans (hg.order_bound hh')
    omega
  subst z
  have hq := inward_source hp (nonpos V a b) hj
  have hq' : localJac (↑(b*54-a*24:ℕ)) (↑(b*81:ℕ)) U (zoom a b V) =
      MvPolynomial.C ((b:K)*d)*x K^(b*138-a*23) := by
    rw [zoom_zero,Nat.cast_sub (by omega : a*24 ≤ b*54)]
    push_cast
    rw [show (-((a:ℤ)*24)+0+a+b*↑(138:ℕ)).toNat = b*138-a*23 by omega,
      ← sub_eq_add_neg,add_zero,Int.cast_natCast] at hq
    exact hq
  obtain ⟨_,w,hpos,hdiv⟩ := outer_alternative (by omega : 0 < (border U).natDegree) hq'
    (mul_ne_zero (Nat.cast_ne_zero.mpr hb.ne') hd) (by omega) (by rw [hdeg]; omega) ht
  rw [show (↑(b*54-a*24:ℕ):ℤ) = (b:ℤ)*54-a*24 by omega,
    show (↑(b*138-a*23:ℕ):ℤ)-((b:ℤ)*54-a*24)-↑(b*81:ℕ) = b*3+(a:ℤ) by omega] at hdiv
  by_cases heq : w = 0
  · subst w; exact arith ha hl hn (by omega) hdiv
  have h₁ := hg.mass hf heq
  have h₂ := Nat.le_mul_of_pos_left ((border U).rootMultiplicity w) hb
  have h₃ := Int.le_of_dvd (by positivity) hdiv
  have h₄ := mul_le_mul_of_nonneg_left (show (↑((border U).rootMultiplicity w):ℤ) ≤ 5 by omega)
    (show 0 ≤ (b:ℤ)*3+a by omega)
  omega

theorem twenty_four {B G U V : Plane K} {i N : ℕ} {d : K} (hd : d ≠ 0)
    (hj : localJac 54 81 P V = MvPolynomial.C d * x K^138)
    (hs : Source P Q 54 774 (-3)) (h : Piece P (G*Q) B U 24 N)
    (he : border B = X^24) (hi : i+2*54 < N) (ht : 54+i = 774+3)
    (hg : (border G).eval 0 = 0) : entry U i 23 = 0 := by
  by_contra hn
  have hp := h.starts (by decide) he (by omega)
  obtain ⟨a,b,ha,hb,hle,hw,hc⟩ := slope hp (by decide) (by decide : 0 < 24)
  have hu : a ≤ b := by omega
  obtain ⟨Y,hY⟩ := zoom_at_zero hg (le_refl a) hu
  by_cases hab : a = b
  · have hv := h.factor_weight (by decide) he hi hn hs (by decide) ha hb
      (by omega) hw (show x K^a ∣ zoom a b G from ⟨Y,hY⟩)
    subst b
    obtain rfl : i = 723 := by omega
    norm_num at hv
    omega
  have hle' : a*24 ≤ b*54 := by omega
  obtain ⟨j,n,T,hj',_,hN,hT,hT'⟩ := h.gain (by decide) he hi hn ha hb hle' hw hY
  obtain ⟨z,l,D,W,hl,hlk,hz,hW,hD,hW'⟩ := hT.pole (by decide) (by omega : j < n) hT'
  have hg' := ((hs.change (by decide) hle' hw).multiple Y).centered z
  have h₁ := hW.power_weight hl hD hN hW' hg' (less_count
    (shift_excess (by decide : (-3:ℤ)*↑(24:ℕ) ≤ ↑(54:ℕ)) hle') hlk)
  obtain ⟨hcop,hwide⟩ := hc (by omega)
  have h₂ := small hd hj hp ha (by omega) hcop hwide hw z
  have hl' : l ≤ 18 := hz.symm.le.trans h₂
  obtain rfl : i = 723 := by omega
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left
    (show (l:ℤ) ≤ 18 by omega) (by omega))
  omega

end Three

end J2.ThreeEightyNine.Eights
