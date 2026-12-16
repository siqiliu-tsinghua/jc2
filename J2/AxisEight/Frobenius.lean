module

public import J2.AxisEight.Poles
public import J2.Check.PackedFrobenius

/-! # A five-term trace identity verified modulo 53 -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Polynomial Check.Packed

variable {K : Type*} [Field K] {P Q U V W Z T : Plane K} {J j k z a u v w c e : K}
    {A B F G H I M N D E R L p q f g h b d r s t : K[X]} {i l m n : ℕ}

/-- The monic form of 10 X^5 + 15 X^4 + 15 X^3 + 45 X^2 + 27 in characteristic 53. -/
def poly53 := monicWord 53 [8,0,31,28,28]

variable [CharP K 53] {x : K}

theorem encode53 (hx : quintic x = 0) : Encodes x poly53 0 := by
  have he : monicVal x [8,0,31,28,28] = 0 := by
    have hp : (53:K) = 0 := by simpa using CharP.cast_eq_zero K 53
    have hn : (10:K) ≠ 0 := by
      simpa using (CharP.cast_eq_zero_iff K 53 10).not.mpr (by decide)
    norm_num [monicVal]
    apply mul_left_cancel₀ hn
    unfold quintic at hx
    linear_combination hx + (1+5*x^2+5*x^3+5*x^4)*hp
  exact he ▸ monic_ok (by decide : 0 < 53) x [8,0,31,28,28]

theorem power53 {n r : ℕ} (hx : quintic x = 0) (cs : HalfPowers)
    (hc : powers 53 poly53 n (byte 32 r) cs = true) :
    Encodes x (byte 32 r) (x^n) := by
  obtain ⟨u,hu⟩ := byte_ok x 32 r
  rw [← powers_ok (by decide : 0 < 53) (encode53 hx) hu hc]
  exact hu

/-
For n = 2·53^j the bytes encode the remainder of X^n.
At each step the pair stores the remainder at ⌊n/2⌋ and the
negative quotient after squaring and including the parity bit.
-/
theorem frob1 (hx : quintic x = 0) :
    Encodes x (byte 32 60835236889) (x^(2*53^1)) :=
  power53 hx
    [(56257021700,721491221),(141936232452,103416012827),(60213890816,271581467),
     (60315413772,69374120192),(16777216,13340),(256,0)] (by decide +kernel)

theorem frob2 (hx : quintic x = 0) :
    Encodes x (byte 32 30820338192) (x^(2*53^2)) :=
  power53 hx
    [(34980500784,706871584),(223708452365,223660410886),(73873362737,489889582),
     (103467650611,119089716),(142305534229,103953804813),(133833039652,198223926577),
     (17902542103,159772050463),(94558104335,197904892452),(81941835553,43288039203),
     (107795054637,186656528),(65536,52),(256,0)] (by decide +kernel)

theorem frob3 (hx : quintic x = 0) :
    Encodes x (byte 32 112543739947) (x^(2*53^3)) :=
  power53 hx
    [(64763472692,672996909),(34379734030,180844170785),(706675463,9770),
     (13072406319,189431946530),(30772563737,17887079463),(180994908173,640558371),
     (154890674976,489826842),(154871400751,487600922),(302919178,3089191),
     (30251221524,18053928489),(91000941837,607259945),(77379215651,202267305520),
     (82461732867,168306987),(141919989534,404828955),(125160463151,120586279),
     (4294967296,223810619943),(65536,0),(256,0)] (by decide +kernel)

theorem frob4 (hx : quintic x = 0) :
    Encodes x (byte 32 26108437512) (x^(2*53^4)) :=
  power53 hx
    [(73417630235,487532593),(133731327764,198239989514),(39091180840,422782761),
     (150878233893,790570522),(185053155885,101130795),(94977262386,198122607924),
     (124674059561,30637763118),(116704685097,219158791),(167574252843,270732327),
     (176380581125,254355242),(159517780014,39528240943),(354749701,2368275),
     (133345514281,774059037),(43152119825,101715222),(94842596106,197805216022),
     (56606532113,185323948329),(42969403401,102238253),(146767162122,168696611),
     (60835571234,269682461),(43437469462,103756554),(185558305839,26173638672),
     (16777216,3415079),(256,0)] (by decide +kernel)

theorem trace53 (hx : quintic x = 0) :
    4*(x^2+x^(2*53^1)+x^(2*53^2)+x^(2*53^3)+x^(2*53^4))+3 = 0 := by
  have h₀ := (variable_word x).mul (variable_word x)
  rw [← sq] at h₀
  have ht := (constant x 4).mul ((((h₀.add (frob1 hx)).add (frob2 hx)).add (frob3 hx)).add (frob4 hx))
  have he := (ht.add (constant x 3)).zero (p := 53) (by decide +kernel)
  exact he

end J2.AxisEight
