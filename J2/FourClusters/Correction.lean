module

public import J2.FourClusters.Center

/-! # Only the sixth-order correction can enter the first eight normalized rows -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial hiding C
open Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}


open MvPolynomial in
theorem truncate {F : ℕ → Plane K → Plane K → Plane K}
    (h : Expansion 3 4 F) (A B : Plane K) :
    ∃ (p q : K) (T : Plane K),
      F 3 A B = B^3-A^4-C p*x K^3*A*B^2-C q*x K^6*A^2*B+x K^9*T := by
  induction h with
  | base => exact ⟨0,0,0,by simp⟩
  | @sub F r s k _ hk he d ih =>
    obtain ⟨p,q,T,ht⟩ := ih
    dsimp only
    by_cases h₁ : k = 1
    · obtain ⟨rfl,rfl⟩ : r = 1 ∧ s = 2 := by omega
      subst k
      refine ⟨p+d,q,T,?_⟩
      rw [ht,map_add]; ring
    by_cases h₂ : k = 2
    · obtain ⟨rfl,rfl⟩ : r = 2 ∧ s = 1 := by omega
      subst k
      refine ⟨p,q+d,T,?_⟩
      rw [ht,map_add]; ring
    refine ⟨p,q,T-C d*x K^(k*3-9)*A^r*B^s,?_⟩
    have he' : x K^(k*3) = x K^9*x K^(k*3-9) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
    rw [ht,he']; ring

def corrected (A B : Plane K) (p : K) : Plane K :=
  B-x K^3*(MvPolynomial.C p*A)

open MvPolynomial in
theorem adjust_cube [CharZero K] (A B : Plane K) (p q : K) (T : Plane K) :
    ∃ r : K, ∃ U : Plane K, (corrected A B (p/3))^3-A^4 =
      (B^3-A^4-C p*x K^3*A*B^2-C q*x K^6*A^2*B+x K^9*T)+
      x K^6*(C r*(A^2*corrected A B (p/3)))+x K^9*U := by
  let c := p/3
  have he : p = 3*c := by unfold c; ring
  refine ⟨q+3*c^2,C ((q+3*c^2)*c-c^3)*A^3-T,?_⟩
  change (B-x K^3*(C c*A))^3-A^4 = _ + x K^6*(C _*(A^2*(B-x K^3*(C c*A))))+_
  rw [he]
  simp only [map_mul,map_ofNat,map_add,map_pow,map_sub]
  ring

theorem Angular.correct (ha : Angular A 135) (hb : Angular B 180) (p : K) :
    Angular (corrected A B p) 180 := by
  intro i j he
  rw [corrected,entry_sub] at he
  by_cases h : entry B i j = 0
  · rw [h,zero_sub,neg_ne_zero] at he
    have hi : 3 ≤ i := by
      by_contra! hi
      exact he (x_dvd_entry (dvd_mul_right _ _) hi _)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [add_comm,entry_pad,entry_scale] at he
    have ht := ha i j (right_ne_zero_of_mul he)
    omega
  exact hb _ _ h

theorem corrected_border (A B : Plane K) (p : K) : border (corrected A B p) = border B := by
  simp [corrected]

structure Corner (A B : Plane K) (u J : K) : Prop where
  un : u ≠ 0
  jn : J ≠ 0
  form : EndForm 3 4 3 4 (border A) (border B) u (4*J)
  first : Angular A 135
  second : Angular B 180
  one : entry A 1 8 = 0
  five : entry A 5 8 = 0
  residual : ∃ r : K, ∃ R S : Plane K, Angular R 240 ∧
    B^3-A^4 = R+x K^6*(MvPolynomial.C r*(A^2*B))+x K^9*S

theorem Site.corner [CharZero K] (s : Site P Q a b l J) :
    ∃ f A B p, View P Q b f A B ∧ Corner A (corrected A B p) (a*(b-l)) (J/3) := by
  obtain ⟨f,A,B,h,e,h₁,h₅⟩ := s.centered
  obtain ⟨F,ef,hf⟩ := h.error s
  obtain ⟨p,q,T,ht⟩ := truncate ef A B
  obtain ⟨r,U,hu⟩ := adjust_cube A B p q T
  refine ⟨_,_,_,p/3,h,mul_ne_zero s.hn (sub_ne_zero.mpr s.sep),div_ne_zero s.jn (by norm_num),
    by rwa [corrected_border],angular h.left,(angular h.left).correct (angular h.right) _,
    h₁,h₅,r,_,U,hf,?_⟩
  rwa [ht]

end J2.FourClusters
