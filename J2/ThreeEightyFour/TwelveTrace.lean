module

public import J2.ThreeEightyFour.TwelveMotion
public import J2.Residue.Combine
import J2.Twin.Rows
import J2.Residue.FirstIndex

/-! # The weighted contribution of an odd terminal variation -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {A B : K[X]} {c : K}

omit [IsAlgClosed K] [CharZero K] in
theorem trace_dilate (hd : A.natDegree = 6) (hv : Amplitude A B v) (a b c : K) (n : ℕ) :
    Amplitude (A^2)
      (C b*(A*dilate 3 n c B-dilate 2 n c A*B)+C (2*a)*(A*B))
      (2*((b*c*(6-n:K)+a)*v)) := by
  have hh := ((Amplitude.deriv (A := A) (by omega) (X*B)).scale (2*b*c*(n-5:K))).add
    (hv.extend.scale (2*(b*c*(6-n:K)+a)))
  rw [mul_zero,zero_add,mul_assoc 2 _ v] at hh
  convert hh using 1
  simp only [dilate,derivative_mul,derivative_X,map_mul,map_add,map_sub,map_ofNat,map_natCast,
    Nat.cast_ofNat]
  ring

omit [IsAlgClosed K] [CharZero K] in
theorem trace_weight (hp : x K^n ∣ V+mirror V) (hg : x K^n ∣ G-mirror G)
    (hb : border G = C b) (ha : coeffX (G-mirror G) n = C (2*a)) :
    x K^n ∣ G*V+mirror (G*V) ∧
      coeffX (G*V+mirror (G*V)) n = C b*coeffX (V+mirror V) n+C (2*a)*border V := by
  obtain ⟨D,hd⟩ := hp
  obtain ⟨E,he⟩ := hg
  have hh : G*V+mirror (G*V) = x K^n*(mirror G*D+E*V) := by
    rw [map_mul]
    linear_combination mirror G*hd+V*he
  rw [he,coeffX_of_pad] at ha
  refine ⟨⟨_,hh⟩,?_⟩
  rw [hh,hd,coeffX_of_pad,coeffX_of_pad,map_add,map_mul,map_mul,mirror_border,hb,C_comp,ha]

omit [IsAlgClosed K] in
theorem trace_value (hv : Amplitude (border U) (border V) v)
    (hd : (border U).natDegree = 6) (hm : Matches U V n)
    (hp : coeffX (U-mirror U) n = dilate 2 n c (border U))
    (hq : coeffX (V+mirror V) n = dilate 3 n c (border V))
    (hn : n%2 = 1) (hi : n < i) (he : Even i)
    (hg : x K^n ∣ G-mirror G) (hb : border G = C b) (ha : coeffX (G-mirror G) n = C (2*a))
    (ht : AtIndex U (G*V) 6 i n w) :
    w = (b*c*(6-n:K)+a)*v := by
  obtain ⟨h₁,h₂⟩ := trace_weight hm.2 hg hb ha
  have hs : border (mirror U) = border U := by
    obtain ⟨D,hd⟩ := hm.1
    have hh := congrArg border hd
    rw [map_sub,map_mul,map_pow,border_x,zero_pow (by omega : n ≠ 0),zero_mul] at hh
    exact (sub_eq_zero.mp hh).symm
  have hh := ht.reflection (by decide) he hn hi hd hs hm.1 h₁
  rw [h₂,hp,hq,map_mul (border (K := K)) G V,hb] at hh
  have hr := trace_dilate hd hv a b c n
  have hx : 2*w = 2*((b*c*(6-n:K)+a)*v) := by
    apply hh.unique
    convert hr using 1
    ring
  exact mul_left_cancel₀ (by norm_num : (2:K) ≠ 0) hx

omit [IsAlgClosed K] in
theorem Motion.read (h : Motion P Q n c v) (hn : n%2 = 1) (hi : n ≤ 7)
    (hg : x K^n ∣ zoom 1 1 G-mirror (zoom 1 1 G)) (hb : border (zoom 1 1 G) = C b)
    (ha : coeffX (zoom 1 1 G-mirror (zoom 1 1 G)) n = C (2*a))
    (ht : Value P (G*Q) 6 128 (4+n) w) :
    w = (b*c*(6-n:K)+a)*v := by
  obtain ⟨hm,hp,hq⟩ := h.eqs _ _ rfl rfl
  have hh := ht.focus_weight (M := 112) (j := n) (n := 9) (by decide)
    (by decide : 0 < 1) (by decide : 0 < 1) h.tie.first h.tie.second one_ne_zero 1
    (by omega) (by decide)
  simp only [map_one,one_mul,div_one] at hh
  apply trace_value h.amp _ hm hp hq hn (by omega : n < 112) (by decide) hg hb ha hh
  exact h.degree

end J2.ThreeEightyFour.Twelve
