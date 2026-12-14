module

public import J2.TwoFiftyFive.FourOrbits
public import J2.TwoFiftyFive.FourClock
public import J2.Cover.Masses

/-! # Excluding the single and paired double orbits on the fourfold cover -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive
open Polynomial Residue Poles

variable {K : Type*} [Field K] {a b z J w v : K} {L f : Polynomial K}

theorem pair_amplitude (h : f = (pair4 a b)^2*X) (hz : z^4 = a) :
    amplitude f 2 z = 16*z^7*(a-b)^2 := by
  let T := X^3+C z*X^2+C (z^2)*X+C (z^3)
  have ht : X^4-C a = (X-C z)*T := by
    rw [← hz]
    simp only [T,map_pow]
    ring
  have he : f = (X-C z)^2*((T*(X^4-C b))^2*X) := by rw [h,pair4,ht]; ring
  rw [amplitude_factor he,← hz]
  simp [T]
  ring

theorem orbit_law (hf : f = (pair4 a b)^2*X) (hz : z^4 = a) (hn : z ≠ 0)
    (he : 9*w^3*(amplitude f 2 z)^2 = -J*z^6) :
    2304*w^3*a^2*(a-b)^4 = -J := by
  rw [pair_amplitude hf hz,← hz] at he
  rw [← hz]
  apply mul_right_cancel₀ (pow_ne_zero 6 hn)
  linear_combination he

theorem pair_impossible [CharZero K] (hn : J ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : 2304*w^3*a^2*(a-b)^4 = -J) (hv : 2304*v^3*b^2*(b-a)^4 = -J)
    (he : w+v = 0) (hs : 4*(a+b)^2 = 17*(a*b)) : False := by
  have hz : v = -w := by linear_combination he
  rw [hz] at hv
  have h₁ : a^2+b^2 = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination b^2*hu + a^2*hv
  apply mul_ne_zero ha hb
  linear_combination 4*h₁/9-hs/9

open scoped Classical
open Opposite

theorem split_pair (h : Orbits f L 4 1) (hl : L.Monic) (hd : L.natDegree = 4)
    (hn : a ≠ b) (ha : a ∈ doubles L) (hb : b ∈ doubles L) :
    f = (pair4 a b)^2*X := by
  let T := (X-C a)*(X-C b)
  have hp : T^2 ∣ L := by
    have hc : IsCoprime (X-C a) (X-C b) := coprime_linear (by simp [sub_eq_zero,hn])
    unfold T
    rw [mul_pow]
    exact hc.pow.mul_dvd (by rw [← mem_doubles.mp ha]; exact pow_rootMultiplicity_dvd L _)
      (by rw [← mem_doubles.mp hb]; exact pow_rootMultiplicity_dvd L _)
  have ht := (monic_X_sub_C a).mul (monic_X_sub_C b)
  have he : L = T^2 := by
    apply eq_of_monic_of_dvd_of_natDegree_le (ht.pow 2) hl hp
    rw [natDegree_pow,(monic_X_sub_C _).natDegree_mul (monic_X_sub_C _),natDegree_X_sub_C,
      natDegree_X_sub_C,hd]
  rw [h.split,he]
  simp only [T,map_mul,map_pow,map_sub,expand_X,expand_C,pair4,pow_one,mul_comm X]

variable [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}

theorem four_end (g : Four P Q R f J) (h : Orbits f L 4 1) (hl : L.Monic)
    (hu : Cover.Character 17 4 34 P) (hv : Cover.Character 17 4 51 Q)
    (hm : masses L = [2,1,1] ∨ masses L = [2,2]) : False := by
  have ht (z : K) : f.rootMultiplicity z ≤ 2 := by
    by_cases hz : z = 0
    · rw [hz,h.order_zero]; decide
    rw [h.order hz]
    by_contra! h'
    have hh := (masses_mem L).mpr ⟨z^4,(GD.root_mem h.ne).mpr (by omega),rfl⟩
    rcases hm with e|e <;> simp [e] at hh <;> omega
  obtain ⟨W,hw,he⟩ := four_orbits g h hu hv ht
  have hd := masses_total L
  have hh := masses_sum L (fun i => if i = 2 then 1 else 0)
  rw [Finset.sum_boole,Nat.cast_id] at hh
  rcases hm with hm|hm
  · rw [hm] at hh
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (show (doubles L).card = 1 from hh.symm)
    obtain ⟨z,hz,_,h₁⟩ := he a (by simp [ha])
    rw [ha,Finset.sum_singleton] at hw
    simp [hw,hz,g.jn] at h₁
  rw [hm] at hd hh
  obtain ⟨a,b,hn,hb⟩ := Finset.card_eq_two.mp (show (doubles L).card = 2 from hh.symm)
  have h₁ : a ∈ doubles L := by simp [hb]
  have h₂ : b ∈ doubles L := by simp [hb]
  have hf := split_pair h hl hd.symm hn h₁ h₂
  obtain ⟨z,hz,hz',ha⟩ := he a h₁
  obtain ⟨t,ht',ht'',hb'⟩ := he b h₂
  have hf' : f = (pair4 b a)^2*X := by rw [hf,pair4,pair4,mul_comm (X^4-C a)]
  rw [hb,Finset.sum_insert (by simp [hn]),Finset.sum_singleton] at hw
  obtain ⟨S,hS⟩ := g.clock
  exact pair_impossible g.jn (double_ne h h₁) (double_ne h h₂) (orbit_law hf hz' hz ha)
    (orbit_law hf' ht'' ht' hb') hw (four_clock hS g.degree ht hf)

theorem third (g : Branch P Q H z 85 2 3 68 17 17 4 17 13 2) : False := by
  obtain ⟨U,V,R,J,h,hU,hV⟩ := Cover.full g (γ := 21) rfl rfl
  obtain ⟨L,κ,hp,hz⟩ := g.positions
  have hc := g.corners hp hz
  rw [show (Sieve.Edge.mk 68 17 17 4 17 13 2).corners 2 3 = [(0,[2,1,1]),(0,[2,2])]
    by decide +kernel] at hc
  have ho := g.column_positions hp
  have hm : masses L = [2,1,1] ∨ masses L = [2,2] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
    exact hc.imp And.right And.right
  have hd : L.natDegree = 4 := by
    rw [← masses_total]
    rcases hm with e|e <;> rw [e] <;> rfl
  rw [hd] at ho
  exact four_end h ho hp.monic hU hV hm

end J2.TwoFiftyFive
