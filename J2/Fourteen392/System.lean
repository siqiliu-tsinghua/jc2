module

public import J2.Fourteen392.Frame

/-! # 将两处局部定律和五个矩合成九行 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Place
open Polynomial Orbit360 Check.Horner Check.Packed Check.Lanes.Quotient


variable {K R : Type*} [Field K] {x : K} {c : Plan}

structure Face (R : Type*) where
  p : Shape R
  r : R
  u : R
  μ : R
  z : R
  δ : R

section
variable [Add R] [Sub R] [Mul R] [NatCast R] [Pow R ℕ]

def Face.low (L : Face R) (n j : ℕ) :=
  wave L.p L.r L.u L.μ j n - localW L.z (pick 8 j) (front L.p L.r L.u) n

def Face.high (L : Face R) (n j : ℕ) :=
  localU L.z (pick 8 j) (front L.p L.r L.u) (wave L.p L.r L.u L.μ j) (L.δ*pick 7 j) n

def momentRow (L N : Face R) (h η : R) (i j : ℕ) :=
  η^3 * (L.high (4-i) j + pick (9+i) j) +
    h * combine (i+1) (fun k => num (i.choose k) * N.high (4-k) j)

def sides (L N : Face R) (h η : R) : ℕ → Row R
  | 0 => L.low 0
  | 1 => L.low 1
  | 2 => N.low 0
  | 3 => N.low 1
  | 4 => momentRow L N h η 1
  | 5 => momentRow L N h η 0
  | 6 => momentRow L N h η 3
  | 7 => momentRow L N h η 2
  | _ => momentRow L N h η 4

def system (p : Shape R) (u z w h y η : R) : Table R :=
  sides ⟨p,num 0,u,num 1,z,num 1⟩ ⟨p,num 1,y*u,η,w,y^2*η^4⟩ h η

end

def Face.law (L : Face K) (S : K[X]) (J d t : K) (g : Row K) :=
  AtRoot (C L.u*L.p.poly) (C L.μ*S) L.r L.z J t (L.δ*d) g

variable [CharP K 29] {p : Shape K} {S : K[X]} {L N : Face K}
    {u J J' h z w d t η : K} {M g k : Row K}

theorem Face.law.low_eq (ha : L.law S J d t g) (hs : S.natDegree ≤ 6) (M : Row K)
    (n : ℕ) (hn : n ≤ 1) : dot 14 (L.low n) (coords S d t M) = 0 := by
  have ht : Mix (coords S d t M) (pick 8) t := mix_pick _ 8 (by decide)
  have hw := wave_eq hs L.p L.r L.u L.μ d t M n
  have hl := mix_w L.z (front L.p L.r L.u) ht n hn
  have he := (hw.sub hl).eq
  rw [read_w ha n hn,← front_eq,sub_self] at he
  exact he

theorem Face.law.high_eq (ha : L.law S J d t g) (hs : S.natDegree ≤ 6) (M : Row K)
    (n : ℕ) (hn : n ≤ 4) : Mix (coords S d t M) (L.high n) (g n) := by
  have ht : Mix (coords S d t M) (pick 8) t := mix_pick _ 8 (by decide)
  have hd : Mix (coords S d t M) (pick 7) d := mix_pick _ 7 (by decide)
  have hw := wave_eq hs L.p L.r L.u L.μ d t M
  rw [read_u ha n hn,← front_eq]
  exact mix_u L.z (front L.p L.r L.u) ht (W := wave L.p L.r L.u L.μ) hw (hd.scale L.δ) n hn

theorem moment_eq (hl : L.law S J d t g) (hr : N.law S J' d t k) (hs : S.natDegree ≤ 6)
    (i : ℕ) (hi : i ≤ 4) (hm : η^3*(g (4-i)+t*M i) +
      h*(∑ j ∈ Finset.range (i+1), (i.choose j:K)*k (4-j)) = 0) :
    dot 14 (momentRow L N h η i) (coords S d t M) = 0 := by
  have hu : Mix (coords S d t M) (pick (9+i)) (t*M i) := by
    have he := mix_pick (coords S d t M) (9+i) (by omega)
    rw [coords,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      Nat.add_sub_cancel_left] at he
    exact he
  have hv := mix_combine (v := coords S d t M)
    (f := fun j l => num (i.choose j)*N.high (4-j) l) (g := fun j => num (i.choose j)*k (4-j))
    (n := i+1) (fun j _ => (hr.high_eq hs M (4-j) (by omega)).scale _)
  have he := ((((hl.high_eq hs M (4-i) (by omega)).add hu).scale (η^3)).add (hv.scale h)).eq
  rw [combine_eq] at he
  exact he.trans hm

theorem Joined_rows (ha : Joined (C u*p.poly) S h η z w J J' d t g k M) :
    ∀ n ≤ 8, dot 14 (system p u z w h h⁻¹ η n) (coords S d t M) = 0 := by
  let L : Face K := ⟨p,num 0,u,num 1,z,num 1⟩
  let N : Face K := ⟨p,num 1,h⁻¹*u,η,w,h⁻¹^2*η^4⟩
  have hl : L.law S J d t g := by
    simpa [Face.law,L,num] using ha.left
  have hr : N.law S J' d t k := by
    simpa [Face.law,N,num,map_mul,mul_assoc] using ha.right
  have hm (i) (hi : i ≤ 4) := moment_eq hl hr ha.degree i hi (ha.moment i hi)
  intro n hn
  interval_cases n
  · exact hl.low_eq ha.degree M 0 (by decide)
  · exact hl.low_eq ha.degree M 1 (by decide)
  · exact hr.low_eq ha.degree M 0 (by decide)
  · exact hr.low_eq ha.degree M 1 (by decide)
  · exact hm 1 (by decide)
  · exact hm 0 (by decide)
  · exact hm 3 (by decide)
  · exact hm 2 (by decide)
  · exact hm 4 (by decide)

theorem Joined_block (ha : Joined (C u*p.poly) S h η z w J J' d t g k M)
    (hn : t ≠ 0 ∨ d ≠ 0 ∨ S ≠ 0) (hp : (solve 8 (system p u z w h h⁻¹ η)).1 ≠ 0) :
    balance (solve 8 (system p u z w h h⁻¹ η)).2 M = 0 := by
  obtain ⟨he,hz⟩ := solve_ok (d := 6) (Joined_rows ha) hp
  rw [balance_eq] at he
  rcases mul_eq_zero.mp he with he|ht
  · exact he
  have hw (j : ℕ) (_ : j < 6) : coords S d t M (8+j) = 0 := by
    simp [coords,ht,show ¬8+j<7 by omega,show 8+j ≠ 7 by omega]
  obtain ⟨hd,hs⟩ := coords_zero ha.degree (hz hw)
  simp [ht,hd,hs] at hn

end J2.Fourteen392.Place
