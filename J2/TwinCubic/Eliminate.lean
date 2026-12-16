module

public import J2.Poles.TripleLaw

/-! # Two exact identities excluding the symmetric clock variables -/

@[expose] public section
noncomputable section
namespace J2.TwinCubic
open Polynomial Poles

variable {K : Type*} [Field K] [CharZero K]
    {a b c d e q r s t u v w z x y J : K}

set_option maxHeartbeats 1200000 in
private theorem first (hc : c = 0)
    (hf : 4*(18*c*s-270*c-60*u-35*s^2-450*s-2700)+35*u^2 = 0)
    (hg : (9*c+35*s+225)*u+4*(30*s+135) = 0)
    (hh : 4*(-7*c*s^2-90*c*s+36*c+90*u+900)-7*c*u^2 = 0) : False := by
  apply (show (56672640:K) ≠ 0 by norm_num)
  linear_combination
    (-11592*u - 39744)*hf +
    (-46368*s - 251424)*hg +
    (-4536*s + 1127*u^2 - 15134*u - 65776)*hh +
    (-127008*s^3 + 31556*s^2*u^2 - 423752*s^2*u - 3474688*s^2 + 373968*s*u^2 -
      4196304*s*u - 20164608*s + 7889*u^4 - 105938*u^3 - 622720*u^2 -
      8077248*u - 33451776)*hc

set_option maxHeartbeats 1200000 in
private theorem second (hc : c^2+8 = 0)
    (hf : 12*(18*c*s-270*c-60*u-35*s^2-450*s-2700)+35*u^2 = 0)
    (hg : (9*c+35*s+225)*u+12*(30*s+135) = 0)
    (hh : 12*(-7*c*s^2-90*c*s+36*c+90*u+900)-7*c*u^2 = 0) : False := by
  apply (show (6172780035966907158866467584:K) ≠ 0 by norm_num)
  linear_combination
    (16389029816880490276500*c*s^2 - 51466031898169183042650*c*s*u -
      284383238085524658456936*c*s + 1715994939762130796125*c*u^2 - 434662738466708278462950*c*u -
      3017404549296348442891560*c - 139396844109398576452500*s*u - 1501225262086122232077600*s -
      4078133460425048717280*u^2 - 1033023145642853106262500*u - 9063826462209395158601760)*hf +
    (8405818920530158554000*c*s*u + 102932063796338366085300*c*u^2 -
      1022887700576044272001872*c*u - 67183148304873835422710400*c -
      1672762129312782917430000*s^2 - 97875203050201169214720*s*u - 22155390550748106883980000*s +
      139396844109398576452500*u^2 - 11267821205238797214800400*u - 163076041743005926808912160)*hg +
    (2548833412765655448300*c*u^2 - 1873241904450538181862864*c - 81945149084402451382500*s^2 +
      257330159490845915213250*s*u + 1421916190427623292284680*s + 8579974698810653980625*u^2 +
      1531187690569157646002250*u + 4483814090743740475355400)*hh +
    (-3540030440446185899724000*s^3 + 214102006672315057657200*s^2*u^2 +
      11116662890004543537212400*s^2*u - 42825083940679092553922400*s^2 +
      2306432808513516205215000*s*u^2 - 72862791841259164910188800*s*u -
      2292743565555669866147788800*s + 17841833889359588138100*u^4 -
      926388574167045294767700*u^3 + 552023544545171800756200*u^2 - 803658937888270303415564400*u -
      8967150236997536460403897152)*hc

theorem incompatible (h : c = 0 ∨ c^2 + 8 = 0) (hd : d^2 = c^2-4)
    (hf : 18*c*s-270*c-60*d*t-35*s^2-450*s-35*t^2-2700 = 0)
    (hg : -9*c*t+30*d*s+135*d-35*s*t-225*t = 0)
    (hh : -7*c*s^2-90*c*s+7*c*t^2+36*c+90*d*t+900 = 0) : False := by
  rcases h with h|h
  · have he : d^2+4 = 0 := by linear_combination hd+c*h
    apply first (u := d*t) (s := s) h
    · linear_combination 4*hf+35*t^2*he
    · linear_combination -d*hg+(30*s+135)*he
    · linear_combination 4*hh-7*c*t^2*he
  have he : d^2+12 = 0 := by linear_combination hd+h
  apply second (u := d*t) (s := s) h
  · linear_combination 12*hf+35*t^2*he
  · linear_combination -d*hg+(30*s+135)*he
  · linear_combination 12*hh-7*c*t^2*he

end J2.TwinCubic
