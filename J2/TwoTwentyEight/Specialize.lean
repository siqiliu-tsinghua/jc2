module

public import J2.TwoTwentyEight.Projection
public import J2.Check.PackedReplace

/-! # Specializing the endpoint data without choosing a seventeenth root -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight.Candidate
open Polynomial Check

open Check.Packed Angular

def angleKey := label 37
def freeKey := label 38
def topKey := label 16
def lastKey := label 22
def sixthKey := label 23

def leftD (i : Fin 5) := residue 5189 (1220*(mark i).p1)
def rightD (j : Fin 5) := prod (power 1) (residue 5189 (1775*(mark j).p1))
def leftE (i : Fin 5) := residue 5189 (1220*1220*(mark i).p2)
def rightE (j : Fin 5) := prod (power 2) (residue 5189 (1775*1775*(mark j).p2))

/-- Replace the endpoint values, including both occurrences of a square. -/
def specialize (i j : Fin 5) (s : Check.Sum) : Expr :=
  let a := replaceFactor (label 0) freeKey (leftD i)
  let b := replaceFactor (label 1) freeKey (rightD j)
  let e := replaceFactor (label 2) (freeKey*freeKey) (leftE i)
  let f := replaceFactor (label 3) (freeKey*freeKey) (rightE j)
  f (e (b (b (a (a (liftSum 5189 s))))))

def equation (i j : Fin 5) : Expr :=
  [(1,plus (power 17) (residue 5189 (-(ratio i j:ℤ))))]

def plain (m : ℕ) : Expr := [(m,lit 1)]
def coeff (n : ℕ) (z : ℤ) := prod (power n) (residue 5189 z)

def gap (moving : Bool) (i j : Fin 5) (a b : ℤ) (h : Fin 5) (m : ℤ) (n t : ℕ) :=
  merge (scale 1 (coeff 0 (a*1220*(mark i).z)) (plain freeKey))
    (merge (scale 1 (coeff 5 (b*1775*(mark j).z)) (plain freeKey))
      (scale 1 (coeff n (2*m*(mark h).z)) (specialize i j (known moving t))))

def gapL (moving : Bool) (i j : Fin 5) := gap moving i j (4+7*4798) 2 i 1220 0 4
def gapR (moving : Bool) (i j : Fin 5) := gap moving i j (-2) (-4+7*2844) j 1775 4 5

def pairCore (s t : Expr) :=
  merge (scale 1 (residue 5189 16) s) (scale 1 (residue 5189 (18-14*554)) t)

def pairExpr (i j : Fin 5) :=
  pairCore (specialize i j (known false 20)) (specialize i j (known false 21))

variable {K : Type*} [Field K] {moving : Bool} (c : Candidate K moving)

abbrev Enc (w : Word) (v : K) := Encodes (value c.assign angleKey) w v
abbrev Read (e : Expr) (v : K) := Means c.assign angleKey e v

theorem angle_val : value c.assign angleKey = c.r := c.val (i := 37) (by decide)
theorem free_val : value c.assign freeKey = c.d := c.val (i := 38) (by decide)
theorem top_val : value c.assign topKey = c.U.coeff 10 := c.val (i := 16) (by decide)
theorem sixth_val : value c.assign sixthKey = c.D.coeff 6 := c.val (i := 23) (by decide)
theorem last_val : value c.assign lastKey = c.D.coeff 5 := c.val (i := 22) (by decide)

theorem power_enc (n : ℕ) : c.Enc (power n) (c.r^n) := by
  rw [Enc,c.angle_val]
  exact power_ok _ _

theorem plain_ok (x : ℕ) : c.Read (plain x) (value c.assign x) :=
  Means.term c.assign angleKey x

variable [CharP K 5189]

theorem enc_res (z : ℤ) : c.Enc (residue 5189 z) (z:K) :=
  residue_ok (by decide : 0 < 5189) _ _

theorem angle_ok : c.Read (equation c.i c.j) 0 := by
  have h := Means.atom (σ := c.assign) (k := angleKey) 1
    ((c.power_enc 17).add (c.enc_res (-(ratio c.i c.j:ℤ))))
  rw [c.eqn,Int.cast_neg,Int.cast_natCast,add_neg_cancel,mul_zero] at h
  exact h

theorem specialize_ok (s : Check.Sum) : c.Read (specialize c.i c.j s) (Check.eval c.assign s) := by
  have a : c.Enc (leftD c.i) ((model K).eval 0*(mark c.i).p1) := by
    rw [model_left]
    simpa [leftD] using c.enc_res (1220*(mark c.i).p1)
  have b : c.Enc (rightD c.j) (c.r*((model K).eval 1*(mark c.j).p1)) := by
    rw [model_right]
    simpa [Enc,rightD] using (c.power_enc 1).mul (c.enc_res (1775*(mark c.j).p1))
  have e : c.Enc (leftE c.i) (((model K).eval 0)^2*(mark c.i).p2) := by
    rw [model_left,sq]
    have h := c.enc_res (1220*1220*(mark c.i).p2)
    rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] at h
    exact h
  have f : c.Enc (rightE c.j) (c.r^2*(((model K).eval 1)^2*(mark c.j).p2)) := by
    rw [model_right,sq (1775:K)]
    have h := c.enc_res (1775*1775*(mark c.j).p2)
    rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] at h
    exact (c.power_enc 2).mul h
  have ha : value c.assign (label 0) = value c.assign freeKey*((model K).eval 0*(mark c.i).p1) := by
    rw [c.free_val,c.val (by decide),show c.coordinate 0 = c.D.eval 0 from rfl,c.data.left.first]
    ring
  have hb : value c.assign (label 1) =
      value c.assign freeKey*(c.r*((model K).eval 1*(mark c.j).p1)) := by
    rw [c.free_val,c.val (by decide),show c.coordinate 1 = c.D.eval 1 from rfl,c.data.right.first]
    ring
  have he : value c.assign (label 2) =
      value c.assign (freeKey*freeKey)*(((model K).eval 0)^2*(mark c.i).p2) := by
    rw [value_mul,c.free_val,c.val (by decide),show c.coordinate 2 = c.E.eval 0 from rfl,
      c.data.left.second]
    ring
  have hf : value c.assign (label 3) =
      value c.assign (freeKey*freeKey)*(c.r^2*(((model K).eval 1)^2*(mark c.j).p2)) := by
    rw [value_mul,c.free_val,c.val (by decide),show c.coordinate 3 = c.E.eval 1 from rfl,
      c.data.right.second]
    ring
  have h := lift_ok (by decide : 0 < 5189) c.assign angleKey s
  have h₁ := (h.replaceFactor a ha).replaceFactor a ha
  have h₂ := (h₁.replaceFactor b hb).replaceFactor b hb
  exact (h₂.replaceFactor e he).replaceFactor f hf

theorem coeff_ok (n : ℕ) (z : ℤ) : c.Enc (coeff n z) (c.r^n*(z:K)) :=
  (c.power_enc n).mul (c.enc_res z)

theorem known_read {t : ℕ} (ht : t < 512) :
    c.Read (specialize c.i c.j (known moving t)) (c.coordinate t) := by
  rw [← c.known_ok ht]
  exact c.specialize_ok _

theorem gap_ok (a b : ℤ) (h : Fin 5) (m : ℤ) (n t : ℕ) (ht : t < 512) :
    c.Read (gap moving c.i c.j a b h m n t)
      ((a:K)*1220*(mark c.i).z*c.d+(c.r^5*((b:K)*1775*(mark c.j).z)*c.d+
        c.r^n*(2*(m:K)*(mark h).z)*c.coordinate t)) := by
  have hd := c.plain_ok freeKey
  rw [c.free_val] at hd
  have ha := hd.scalar (c.coeff_ok 0 (a*1220*(mark c.i).z))
  have hb := hd.scalar (c.coeff_ok 5 (b*1775*(mark c.j).z))
  have hc := (c.known_read ht).scalar (c.coeff_ok n (2*m*(mark h).z))
  simpa only [Read,gap,Int.cast_natCast,Int.cast_mul,Int.cast_ofNat,pow_zero,one_mul]
    using ha.merge (hb.merge hc)

theorem left_ok : c.Read (gapL moving c.i c.j) c.L := by
  have h := c.gap_ok (4+7*4798) 2 c.i 1220 0 4 (by decide)
  rw [show c.coordinate 4 = c.u from rfl] at h
  simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat] at h
  rw [gapL,L,leftGap,model_left,model_right,momentValue,momentValue,momentSlope,c.speeds.1]
  convert h using 1
  ring

theorem right_ok : c.Read (gapR moving c.i c.j) c.R := by
  have h := c.gap_ok (-2) (-4+7*2844) c.j 1775 4 5 (by decide)
  rw [show c.coordinate 5 = c.v from rfl] at h
  simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_neg] at h
  rw [gapR,R,rightGap,model_left,model_right,momentValue,momentValue,momentSlope,c.speeds.2]
  convert h using 1
  ring

variable (c : Candidate K)

theorem pair_read {s t : Expr} (h : c.Read s (c.coordinate 20)) (g : c.Read t (c.coordinate 21)) :
    c.Read (pairCore s t) c.pairLine := by
  have ht := h.scalar (c.enc_res 16)
  have hu := g.scalar (c.enc_res (18-14*554))
  have hh := ht.merge hu
  have hm : (model K).coeff 1 = 554 := by simp [model,coeff_ofNat_mul]
  rw [pairLine,hm]
  rw [show c.coordinate 20 = c.D.coeff 3 from rfl,
    show c.coordinate 21 = c.D.coeff 4 from rfl] at hh
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat] at hh
  exact hh

attribute [local irreducible] pairCore

theorem pair_ok : c.Read (pairExpr c.i c.j) c.pairLine :=
  c.pair_read (s := specialize c.i c.j (known false 20)) (t := specialize c.i c.j (known false 21))
    (c.known_read (t := 20) (by decide)) (c.known_read (t := 21) (by decide))

end J2.TwoTwentyEight.Candidate
