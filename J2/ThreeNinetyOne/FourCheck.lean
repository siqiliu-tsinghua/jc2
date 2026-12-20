module

public import J2.ThreeNinetyOne.FourRows
public import J2.ThreeNinetyOne.Seventh
public import J2.Good.Valuation

/-! # All twenty-five terminal pairs modulo 883 -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.FourPair
open Polynomial

variable {K : Type*} [Field K]
    {x y t : K}

open Good IsLocalRing Check Seventh

/-- Remainder in the two columns 1 and t, given t² = s. -/
def parity (s : K) : List ℤ → K × K
  | [] => (0,0)
  | a::l => let r := parity s l; (a+s*r.2,r.1)

def check (s : K) (l : List ℤ) : K :=
  let r := parity s l
  r.1^2-s*r.2^2

theorem parity_eval (t : K) (l : List ℤ) :
    Horner.val t l = (parity (t^2) l).1+t*(parity (t^2) l).2 := by
  induction l with
  | nil => simp [Horner.val,parity]
  | cons a l ih =>
    simp only [parity,Horner.val,ih]
    ring

theorem check_zero (h : Horner.val t constraint = 0) : check (t^2) constraint = 0 := by
  rw [parity_eval] at h
  unfold check
  dsimp only
  linear_combination ((parity (t^2) constraint).1-t*(parity (t^2) constraint).2)*h

theorem check_map {L : Type*} [Field L] (φ : K →+* L) (s : K) (l : List ℤ) :
    φ (check s l) = check (φ s) l := by
  have hp : φ (parity s l).1 = (parity (φ s) l).1 ∧
      φ (parity s l).2 = (parity (φ s) l).2 := by
    induction l with
    | nil => simp [parity]
    | cons a l ih => simp [parity,ih.1,ih.2]
  simp [check,hp.1,hp.2]

def mark : Fin 5 → ℕ
  | 0 => 88
  | 1 => 151
  | 2 => 752
  | 3 => 829
  | 4 => 856

def weight (i : Fin 5) : K := fourWt (mark i : K)

set_option maxRecDepth 4096

local instance : Fact (Nat.Prime 883) := ⟨by decide⟩

set_option maxHeartbeats 3000000 in
private theorem checked_pairs : ∀ i j : Fin 5,
    (weight j : ZMod 883) ≠ 0 ∧ check (-(weight i : ZMod 883)/weight j) constraint ≠ 0 := by
  decide +kernel

section
variable [CharP K 883]

theorem pairs (i j : Fin 5) :
    (weight j : K) ≠ 0 ∧ check (-(weight i : K)/weight j) constraint ≠ 0 := by
  let φ := ZMod.castHom (dvd_refl 883) K
  have he (k : Fin 5) : φ (weight k) = weight k := by simp [weight,fourWt,map_ofNat]
  obtain ⟨h₁,h₂⟩ := checked_pairs i j
  simpa only [check_map, map_div₀, map_neg, he, map_zero] using
    And.intro (φ.injective.ne h₁) (φ.injective.ne h₂)

theorem prime_zero : (883:K) = 0 := by
  rw [← Nat.cast_ofNat,CharP.cast_eq_zero_iff K 883]

theorem split (h : fourEq x = 0) : ∃ i : Fin 5, x = (mark i : K) := by
  unfold fourEq at h
  have hp : (25:K) ≠ 0 := by rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff K 883]; decide
  have hf : 25*(x-88)*(x-151)*(x-752)*(x-829)*(x-856) = 0 := by
    linear_combination h - (75*x^4-72825*x^3+29401480*x^2-4354650960*x+200763639472)*(prime_zero (K := K))
  simp only [mul_eq_zero,hp,false_or,sub_eq_zero] at hf
  rcases hf with (((h|h)|h)|h)|h
  · exact ⟨0,by simpa [mark]⟩
  · exact ⟨1,by simpa [mark]⟩
  · exact ⟨2,by simpa [mark]⟩
  · exact ⟨3,by simpa [mark]⟩
  · exact ⟨4,by simpa [mark]⟩
end

private def coeff : List ℤ := [-131824,115920,-41160,7400,-675,25]

private def wt : List ℤ := [21648,-15456,4200,-520,25]

private theorem coeff_eq (x : K) : Horner.val x coeff = fourEq x := by
  norm_num [coeff,Horner.val,fourEq]
  ring

private theorem wt_eq (x : K) : Horner.val x wt = fourWt x := by
  norm_num [wt,Horner.val,fourWt]
  ring

theorem specialize (O : ValuationSubring K) [CharP (ResidueField O) 883] (h : fourEq x = 0) :
    ∃ i : Fin 5, Red O (fourWt x) (weight i) := by
  have hl : Horner.val (0 : ResidueField O) coeff.reverse ≠ 0 := by
    change ((25:ℤ) : ResidueField O)+0*_ ≠ 0
    norm_num only [zero_mul,add_zero,Int.cast_ofNat]
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 883]
    decide
  obtain ⟨a,ha,he⟩ := Horner.reduce_root ((coeff_eq x).trans h) hl
  rw [coeff_eq] at he
  obtain ⟨i,rfl⟩ := split he
  refine ⟨i,?_⟩
  rw [weight,← wt_eq,← wt_eq]
  exact Horner.red ha _

theorem no_pair [CharZero K] (hx : fourEq x = 0) (hy : fourEq y = 0)
    (he : fourWt x + fourWt y*t^2 = 0) (ht : Horner.val t constraint = 0) : False := by
  obtain ⟨O,hO⟩ := over_prime K (by decide : Nat.Prime 883)
  obtain ⟨i,hu⟩ := specialize O hx
  obtain ⟨j,hv⟩ := specialize O hy
  obtain ⟨hn,hq⟩ := pairs (K := ResidueField O) i j
  have hr : Red O (t^2) (-(weight i)/weight j) :=
    hu.neg.solve hv hn (by linear_combination he) (mul_div_cancel₀ _ hn)
  obtain ⟨a,ha,h⟩ := hr.root (by decide)
  rw [← h] at hq
  exact hq (check_zero ((Horner.red ha _).of_eq_zero ht))

end J2.ThreeNinetyOne.FourPair
