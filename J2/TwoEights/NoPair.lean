module

public import J2.TwoEights.At3
public import J2.TwoEights.At33
public import J2.TwoEights.At36
public import J2.Good.Horner

/-! # Reduction at 109 excludes all three pairs of opposite endpoint parameters -/

@[expose] public section
noncomputable section
namespace J2.TwoEights
open Good Check IsLocalRing

variable {K : Type*} [Field K] {z a b c d e g h j : K}

def endpoint : List ℤ := [25,0,318,0,318,0,25]

theorem split [CharP K 109] (hz : Horner.val z endpoint = 0) :
    z = 3 ∨ -z = 3 ∨ z = 33 ∨ -z = 33 ∨ z = 36 ∨ -z = 36 := by
  have hp : (109:K) = 0 := by simpa using CharP.cast_eq_zero K 109
  have hn : (25:K) ≠ 0 := by rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 109]; decide
  have ht : (z-3)*(-z-3)*((z-33)*(-z-33))*((z-36)*(-z-36)) = 0 := by
    apply mul_left_cancel₀ hn
    norm_num [endpoint,Horner.val] at hz
    linear_combination -hz+(2913325-328623*z^2+552*z^4)*hp
  simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using ht

variable [CharZero K] [IsAlgClosed K] {A : ValuationSubring K}

theorem Rows.reduce [CharP (ResidueField A) 109] (r : Rows z a b c d e g h j)
    {k : ℕ} (hz : Red A z k)
    (kill : ∀ {σ : ℕ → ResidueField A}, Zeroes σ (specialized k) →
      ∀ i ∈ coords, value σ i = 0) : False := by
  let σ : ℕ → K := fun
    | 2 => 1
    | 3 => g
    | 5 => h
    | 7 => j
    | _ => z
  have hy : value σ 2 = 1 := value_prime _ (by decide)
  have hv : value σ 11 = z := value_prime _ (by decide)
  have hh := r.sparse hy (value_prime _ (by decide)) (value_prime _ (by decide))
    (value_prime _ (by decide)) hv
  rw [← hv] at hz
  obtain ⟨ρ,he,hr,i,hi,hn⟩ := hh.project_parameter (by decide) (w := weight) rfl hz
    (by simp [coords,weight]; decide) homogeneous ⟨2,by decide,hy.trans_ne one_ne_zero⟩
  have hi' : value ρ 11 = eval ρ [(1,k)] := by simp [eval,hr,value_one]
  exact hn (kill (Descent.next he hi' 109) i hi)

theorem Rows.no_pair (r : Rows z a b c d e g h j)
    (ho : Eightfold.Angle.Opposite (1-z) (1+z)) : False := by
  obtain ⟨A,hA⟩ := over_prime K (by decide : Nat.Prime 109)
  have ht : Horner.val z endpoint = 0 := by
    unfold Eightfold.Angle.Opposite at ho
    norm_num [Horner.val,endpoint]
    linear_combination ho/32
  have hn : Horner.val (0 : ResidueField A) endpoint.reverse ≠ 0 := by
    have hx : (25 : ResidueField A) ≠ 0 := by
      rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 109]; decide
    simpa [endpoint,Horner.val,List.reverse_cons] using hx
  obtain ⟨u,hu,he⟩ := Horner.reduce_root ht hn
  have hv := hu.neg
  rcases split he with h|h|h|h|h|h
  · rw [h] at hu
    exact r.reduce (k := 3) (by simpa using hu) At3.kill
  · rw [h] at hv
    exact r.flip.reduce (k := 3) (by simpa using hv) At3.kill
  · rw [h] at hu
    exact r.reduce (k := 33) (by simpa using hu) At33.kill
  · rw [h] at hv
    exact r.flip.reduce (k := 33) (by simpa using hv) At33.kill
  · rw [h] at hu
    exact r.reduce (k := 36) (by simpa using hu) At36.kill
  rw [h] at hv
  exact r.flip.reduce (k := 36) (by simpa using hv) At36.kill

end J2.TwoEights
