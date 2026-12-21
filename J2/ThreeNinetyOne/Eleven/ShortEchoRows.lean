module

public import J2.ThreeNinetyOne.Eleven.ShortEcho

/-! # The two low responses repeat modulo seven -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

namespace Echo

variable {ρ σ τ φ : ℕ → K}

theorem drift (hr : Echo O ρ σ) (hv : v ∈ O) (k : ℕ) :
    Echo O (move k 1 v ρ) (move k 1 v σ) :=
  (hr.index 8 (5*k) 48 O.one_mem).add ((hr.pull 1).index 8 (4*k) 56 hv)

theorem shifted (hr : Echo O ρ σ) (k : ℕ) (ha : a ∈ O) :
    Echo O (fun i => a*((i:K)-((k:ℕ):K))*ρ i) (fun i => a*((i:K)-((k:ℕ):K))*σ i) := by
  simpa only [one_mul,add_zero,mul_comm _ a] using hr.index 1 0 k ha

theorem angled (hr : Echo O ρ σ) (m k j : ℕ) :
    Echo O (fun i => ((k:K)-((m*(i-j):ℕ):K))*back j ρ i)
      (fun i => ((k:K)-((m*(i-j):ℕ):K))*back j σ i) := by
  have h := (hr.index m 0 k (a:= -1) (O.neg_mem _ O.one_mem)).pull j
  have he (t : ℕ → K) : back j (fun i => (((m*i+0:ℕ):K)-(k:K))*(-1)*t i) =
      fun i => ((k:K)-((m*(i-j):ℕ):K))*back j t i := by
    funext i
    simp only [back,Nat.cast_zero,add_zero]
    split <;> ring
  rwa [he,he] at h

theorem remove (hr : Echo O ρ σ) (ht : Echo O τ φ) (m k : ℕ) (hj : j < 7) :
    Echo O (peel ρ m k j τ) (peel σ m k j φ) := by
  unfold peel
  simp only [ht.first j hj,mul_assoc (φ j)]
  exact (ht.mul (Red.nat O _).mem).sub ((hr.angled m _ j).mul (ht.integral j))

theorem second (hr : Echo O ρ σ) (hv : v ∈ O) (hz : z ∈ O) :
    Echo O (low2 ρ 1 v z) (low2 σ 1 v z) := by
  apply hr.remove _ 7 37 (by decide : 1 < 7)
  apply hr.remove _ 7 37 (by decide : 0 < 7)
  exact ((hr.pull 2).shifted 7 (O.mul_mem _ _ (Red.nat O 2).mem hz)).sub
    ((hr.drift hv 1).drift hv 0)

theorem third (hr : Echo O ρ σ) (hv : v ∈ O) (hz : z ∈ O) :
    Echo O (low3 ρ 1 v z) (low3 σ 1 v z) := by
  apply hr.remove _ 6 31 (by decide : 2 < 7)
  apply hr.remove _ 6 31 (by decide : 1 < 7)
  apply hr.remove _ 6 31 (by decide : 0 < 7)
  have ht := (hr.drift hv 1).drift hv 0
  exact (((((ht.drift hv 0).sub (ht.mul (O.mul_mem _ _ (Red.nat O 5).mem O.one_mem))).sub
    ((ht.pull 1).mul (O.mul_mem _ _ (Red.nat O 4).mem hv))).sub
    ((hr.pull 2).mul (O.mul_mem _ _ (O.mul_mem _ _ (Red.nat O 12).mem O.one_mem) hz))).sub
    ((hr.pull 3).shifted 8 (O.mul_mem _ _ (O.mul_mem _ _ (Red.nat O 24).mem hv) hz))).mul
    (Red.nat O 6).mem

end Echo

end Short

end J2.ThreeNinetyOne.Eleven
