module

public import J2.Triple364Axis.Project
public import J2.Triple364Axis.Position

/-! # The fourth power of Frobenius distinguishes the positional ratio from the angular ratio -/

@[expose] public section
noncomputable section
namespace J2.Triple364Axis
open Polynomial Residue Poles
open scoped Classical

open Check.Horner
variable {K : Type*} [Field K] [CharP K 19] {x y z : K}
    {f a b c d r t : List ℤ}

theorem double (φ : K →+* K) (hx : val x f = 0)
    (ha : φ x = val x a) (hb : congruent 19 (compose a a) b f d = true) :
    φ (φ x) = val x b := by
  calc
    φ (φ x) = φ (val x a) := congrArg φ ha
    _ = val x b := by rw [map_val,ha,← val_compose]; exact equal_at_root hb hx

theorem fourth_map (φ : K →+* K) (hp : φ x = x^19) (hx : val x f = 0)
    (ha : congruent 19 (power [0,1] 19) a f d = true)
    (hb : congruent 19 (compose a a) b f r = true)
    (hc : congruent 19 (compose b b) c f t = true) :
    φ (φ (φ (φ x))) = val x c := by
  have he : φ x = val x a := by
    rw [hp,← equal_at_root ha hx,val_power]
    simp [val]
  exact double (φ.comp φ) hx (double φ hx he hb) hc

theorem fixed (φ : K →+* K) (hp : φ x = x^19) (hx : val x quartic4 = 0) :
    φ (φ (φ (φ x))) = x := by
  have h := fourth_map φ hp hx
    (a := [9,2,5,5]) (b := [2,15,12,2]) (c := [0,1])
    (d := [4,3,16,5,12,8,13,4,6,3,7,8,14,10,4,7])
    (r := [15,6,7,15,7,5]) (t := [8,1,3,6,9,17])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa [val] using h

theorem mobile (φ : K →+* K) (hp : φ x = x^19) (hx : val x sextic = 0) :
    val (φ (φ (φ (φ x)))) posNum ≠ val x posNum := by
  have h := fourth_map φ hp hx
    (a := [9,13,17,5,13,5]) (b := [17,1,15,12,10,3]) (c := [10,17,5,5,2,5])
    (d := [15,16,12,18,16,14,9,9,2,9,17,13,10,18])
    (r := [1,9,15,11,11,4,15,5,16,12,10,12,14,14,18,3,2,14,17,12])
    (t := [2,7,3,17,9,0,13,17,8,6,9,15,11,8,10,17,7,0,4,12])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro he
  refine Check.Horner.exclude (p := 19) (g := plus (compose [10,17,5,5,2,5] posNum)
    (posNum.map (-1*·))) (u := [14,11,7,0,9,16,11,12,1,7,8,11,3,11,11,18,14,5,5,12,13,7,14,18,11])
    (v := [11,10,7,4,6,6]) (by decide +kernel) hx ?_
  rw [val_plus,val_compose,val_scale,← h,he]
  simp

theorem incompatible (hx : val x sextic = 0) (hy : val y quartic4 = 0)
    (hz : val z quartic4 = 0)
    (he : 34300*(val y angNum+val z angNum)^2 = val x posNum*(val y angNum*val z angNum)) :
    False := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  let φ := _root_.frobenius K 19
  have hn (u : K) (hu : val u quartic4 = 0) : val u angNum ≠ 0 :=
    fun h => Check.Horner.exclude (p := 19) (u := [11,13,5]) (v := [0,7,7,15]) (by decide +kernel) hu h
  have hh := congrArg φ (congrArg φ (congrArg φ (congrArg φ he)))
  simp only [map_mul,map_ofNat,map_pow,map_add,map_val,fixed φ rfl hy,fixed φ rfl hz] at hh
  exact mobile φ rfl hx (mul_right_cancel₀ (mul_ne_zero (hn _ hy) (hn _ hz)) (hh.symm.trans he))

end J2.Triple364Axis
