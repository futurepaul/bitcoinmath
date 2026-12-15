module

public import RhoFloor.Frontier.Track90Log

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

private theorem lg1 : 4.1584292 ≤ lg (1/(0.056)) ∧ lg (1/(0.056)) ≤ 4.1584295 := by
  have h := log_interval (1/(0.056)) 4.1584292 4.1584295 4 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg2 : 0.0831411 ≤ lg (1/(1-(0.056))) ∧ lg (1/(1-(0.056))) ≤ 0.0831414 := by
  have h := log_interval (1/(1-(0.056))) 0.0831411 0.0831414 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem ent2 : 0.3113571 ≤ entropy (0.056) ∧ entropy (0.056) ≤ 0.3113576 := by
  unfold entropy
  constructor <;> linarith [lg1.1,lg1.2,lg2.1,lg2.2]

private theorem lg3 : 5.9657841 ≤ lg (1/(0.016)) ∧ lg (1/(0.016)) ≤ 5.9657844 := by
  have h := log_interval (1/(0.016)) 5.9657841 5.9657844 5 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg4 : 0.0232696 ≤ lg (1/(1-(0.016))) ∧ lg (1/(1-(0.016))) ≤ 0.0232699 := by
  have h := log_interval (1/(1-(0.016))) 0.0232696 0.0232699 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem ent4 : 0.1183498 ≤ entropy (0.016) ∧ entropy (0.016) ≤ 0.1183503 := by
  unfold entropy
  constructor <;> linarith [lg3.1,lg3.2,lg4.1,lg4.2]

private theorem lg5 : 1.1202941 ≤ lg (1/(0.46)) ∧ lg (1/(0.46)) ≤ 1.1202944 := by
  have h := log_interval (1/(0.46)) 1.1202941 1.1202944 1 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg6 : 0.8889685 ≤ lg (1/(1-(0.46))) ∧ lg (1/(1-(0.46))) ≤ 0.8889688 := by
  have h := log_interval (1/(1-(0.46))) 0.8889685 0.8889688 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem ent6 : 0.9953782 ≤ entropy (0.46) ∧ entropy (0.46) ≤ 0.9953787 := by
  unfold entropy
  constructor <;> linarith [lg5.1,lg5.2,lg6.1,lg6.2]

private theorem lg7 : 4.0350468 ≤ lg (1/(0.061)) ∧ lg (1/(0.061)) ≤ 4.0350471 := by
  have h := log_interval (1/(0.061)) 4.0350468 4.0350471 4 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg8 : 0.0908028 ≤ lg (1/(1-(0.061))) ∧ lg (1/(1-(0.061))) ≤ 0.0908031 := by
  have h := log_interval (1/(1-(0.061))) 0.0908028 0.0908031 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem ent8 : 0.3314016 ≤ entropy (0.061) ∧ entropy (0.061) ≤ 0.3314021 := by
  unfold entropy
  constructor <;> linarith [lg7.1,lg7.2,lg8.1,lg8.2]

private theorem lg9 : 5.9040079 ≤ lg (1/(0.0167)) ∧ lg (1/(0.0167)) ≤ 5.9040082 := by
  have h := log_interval (1/(0.0167)) 5.9040079 5.9040082 5 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg10 : 0.0242963 ≤ lg (1/(1-(0.0167))) ∧ lg (1/(1-(0.0167))) ≤ 0.0242966 := by
  have h := log_interval (1/(1-(0.0167))) 0.0242963 0.0242966 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem ent10 : 0.1224874 ≤ entropy (0.0167) ∧ entropy (0.0167) ≤ 0.1224879 := by
  unfold entropy
  constructor <;> linarith [lg9.1,lg9.2,lg10.1,lg10.2]

private theorem lg11 : 3.5063525 ≤ lg (1/(0.088)) ∧ lg (1/(0.088)) ≤ 3.5063528 := by
  have h := log_interval (1/(0.088)) 3.5063525 3.5063528 3 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg12 : 0.1328941 ≤ lg (1/(1-(0.088))) ∧ lg (1/(1-(0.088))) ≤ 0.1328944 := by
  have h := log_interval (1/(1-(0.088))) 0.1328941 0.1328944 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem ent12 : 0.4297584 ≤ entropy (0.088) ∧ entropy (0.088) ≤ 0.4297589 := by
  unfold entropy
  constructor <;> linarith [lg11.1,lg11.2,lg12.1,lg12.2]

private theorem lg13 : 5.2378637 ≤ lg (1/(0.0265)) ∧ lg (1/(0.0265)) ≤ 5.2378640 := by
  have h := log_interval (1/(0.0265)) 5.2378637 5.2378640 5 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg14 : 0.0387470 ≤ lg (1/(1-(0.0265))) ∧ lg (1/(1-(0.0265))) ≤ 0.0387473 := by
  have h := log_interval (1/(1-(0.0265))) 0.0387470 0.0387473 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem ent14 : 0.1765235 ≤ entropy (0.0265) ∧ entropy (0.0265) ≤ 0.1765240 := by
  unfold entropy
  constructor <;> linarith [lg13.1,lg13.2,lg14.1,lg14.2]

private theorem lg15 : 3.2863040 ≤ lg (1/(0.1025)) ∧ lg (1/(0.1025)) ≤ 3.2863043 := by
  have h := log_interval (1/(0.1025)) 3.2863040 3.2863043 3 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg16 : 0.1560160 ≤ lg (1/(1-(0.1025))) ∧ lg (1/(1-(0.1025))) ≤ 0.1560163 := by
  have h := log_interval (1/(1-(0.1025))) 0.1560160 0.1560163 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem ent16 : 0.4768704 ≤ entropy (0.1025) ∧ entropy (0.1025) ≤ 0.4768709 := by
  unfold entropy
  constructor <;> linarith [lg15.1,lg15.2,lg16.1,lg16.2]

private theorem lg17 : 5.0978877 ≤ lg (1/(0.0292)) ∧ lg (1/(0.0292)) ≤ 5.0978880 := by
  have h := log_interval (1/(0.0292)) 5.0978877 5.0978880 5 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg18 : 0.0427538 ≤ lg (1/(1-(0.0292))) ∧ lg (1/(1-(0.0292))) ≤ 0.0427541 := by
  have h := log_interval (1/(1-(0.0292))) 0.0427538 0.0427541 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem ent18 : 0.1903636 ≤ entropy (0.0292) ∧ entropy (0.0292) ≤ 0.1903641 := by
  unfold entropy
  constructor <;> linarith [lg17.1,lg17.2,lg18.1,lg18.2]

private theorem lg19 : 2.5994619 ≤ lg (1/(0.165)) ∧ lg (1/(0.165)) ≤ 2.5994622 := by
  have h := log_interval (1/(0.165)) 2.5994619 2.5994622 2 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg20 : 0.2601517 ≤ lg (1/(1-(0.165))) ∧ lg (1/(1-(0.165))) ≤ 0.2601520 := by
  have h := log_interval (1/(1-(0.165))) 0.2601517 0.2601520 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem ent20 : 0.6461378 ≤ entropy (0.165) ∧ entropy (0.165) ≤ 0.6461383 := by
  unfold entropy
  constructor <;> linarith [lg19.1,lg19.2,lg20.1,lg20.2]

private theorem lg21 : 1.7340887 ≤ lg (1/((0.416-0.165)/(1-0.165))) ∧ lg (1/((0.416-0.165)/(1-0.165))) ≤ 1.7340890 := by
  have h := log_interval (1/((0.416-0.165)/(1-0.165))) 1.7340887 1.7340890 1 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg22 : 0.5158077 ≤ lg (1/(1-((0.416-0.165)/(1-0.165)))) ∧ lg (1/(1-((0.416-0.165)/(1-0.165)))) ≤ 0.5158080 := by
  have h := log_interval (1/(1-((0.416-0.165)/(1-0.165)))) 0.5158077 0.5158080 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem ent22 : 0.8820214 ≤ entropy ((0.416-0.165)/(1-0.165)) ∧ entropy ((0.416-0.165)/(1-0.165)) ≤ 0.8820219 := by
  unfold entropy
  constructor <;> linarith [lg21.1,lg21.2,lg22.1,lg22.2]

private theorem lg23 : 2.9617524 ≤ lg (1/((0.416-0.33)/(1-0.33))) ∧ lg (1/((0.416-0.33)/(1-0.33))) ≤ 2.9617527 := by
  have h := log_interval (1/((0.416-0.33)/(1-0.33))) 2.9617524 2.9617527 2 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg24 : 0.1981926 ≤ lg (1/(1-((0.416-0.33)/(1-0.33)))) ∧ lg (1/(1-((0.416-0.33)/(1-0.33)))) ≤ 0.1981929 := by
  have h := log_interval (1/(1-((0.416-0.33)/(1-0.33)))) 0.1981926 0.1981929 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem ent24 : 0.5529181 ≤ entropy ((0.416-0.33)/(1-0.33)) ∧ entropy ((0.416-0.33)/(1-0.33)) ≤ 0.5529186 := by
  unfold entropy
  constructor <;> linarith [lg23.1,lg23.2,lg24.1,lg24.2]

private theorem lg25 : 0.1427400 ≤ lg (1+4*0.026) ∧ lg (1+4*0.026) ≤ 0.1427403 := by
  have h := log_interval (1+4*0.026) 0.1427400 0.1427403 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg26 : 0.0370306 ≤ lg (1+0.026) ∧ lg (1+0.026) ≤ 0.0370309 := by
  have h := log_interval (1+0.026) 0.0370306 0.0370309 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg27 : 5.2653444 ≤ lg (1/0.026) ∧ lg (1/0.026) ≤ 5.2653447 := by
  have h := log_interval (1/0.026) 5.2653444 5.2653447 5 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg28 : 0.1531566 ≤ lg (1+4*0.028) ∧ lg (1+4*0.028) ≤ 0.1531569 := by
  have h := log_interval (1+4*0.028) 0.1531566 0.1531569 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg29 : 0.0786097 ≤ lg (1+2*0.028) ∧ lg (1+2*0.028) ≤ 0.0786100 := by
  have h := log_interval (1+2*0.028) 0.0786097 0.0786100 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg30 : 7.1584292 ≤ lg (4/0.028) ∧ lg (4/0.028) ≤ 7.1584295 := by
  have h := log_interval (4/0.028) 7.1584292 7.1584295 7 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg31 : 0.1547127 ≤ lg (1+4*0.0283) ∧ lg (1+4*0.0283) ≤ 0.1547130 := by
  have h := log_interval (1+4*0.0283) 0.1547127 0.1547130 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg32 : 0.0794292 ≤ lg (1+2*0.0283) ∧ lg (1+2*0.0283) ≤ 0.0794295 := by
  have h := log_interval (1+2*0.0283) 0.0794292 0.0794295 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg33 : 5.8632175 ≤ lg ((1+0.0693/0.0283)*(1+0.0693^2/0.0283)/0.0693) ∧ lg ((1+0.0693/0.0283)*(1+0.0693^2/0.0283)/0.0693) ≤ 5.8632178 := by
  have h := log_interval ((1+0.0693/0.0283)*(1+0.0693^2/0.0283)/0.0693) 5.8632175 5.8632178 5 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg34 : 1.8522858 ≤ lg ((1+0.6573)*(1+0.6573^2)/0.6573) ∧ lg ((1+0.6573)*(1+0.6573^2)/0.6573) ≤ 1.8522861 := by
  have h := log_interval ((1+0.6573)*(1+0.6573^2)/0.6573) 1.8522858 1.8522861 1 (by decide +kernel)
  norm_num at h ⊢
  exact h


theorem header_capacity :
    entropy 0.46 < 0.997 ∧ 1+512*(entropy 0.46-1) < 0 ∧
    (0.98:ℚ)*0.46*4.5 = 2.0286 ∧ entropy 0.165 + 0.33 < 0.999 ∧
    (1-0.165)*entropy ((0.416-0.165)/(1-0.165)) > 1-2*0.165 ∧
    (1-0.33)*entropy ((0.416-0.33)/(1-0.33)) > 1-2*0.33 := by
  refine ⟨by linarith [ent6.2],by linarith [ent6.2],by norm_num,
    by linarith [ent20.2],by linarith [ent22.1],by linarith [ent24.1]⟩

theorem cave_capacity :
    let x : ℝ := 0.056
    let y : ℝ := 0.016
    let m := 1-(4.5+3)*x-2*y
    x-y = 0.04 ∧ m = 0.548 ∧ 2*x < entropy y ∧ entropy x + 4*x < m ∧
      entropy x + entropy y + 2*y < m ∧ entropy x + 2*x < m := by
  dsimp only
  refine ⟨by norm_num,by norm_num,by linarith [ent4.1],by linarith [ent2.2],
    by linarith [ent2.2,ent4.2],by linarith [ent2.2]⟩

theorem fixed_capacity :
    let x : ℝ := 0.061
    let y : ℝ := 0.0167
    let m := 1-(4.01+3)*x-2*y
    x-y = 0.0443 ∧ 2*x < entropy y ∧
      m*lg (1+4*0.026)+(1-m)*lg (1+0.026)+x*lg (1/0.026)+2*x < m ∧
      entropy x + entropy y + 2*y < m ∧ entropy x + 2*x < m := by
  dsimp only
  refine ⟨by norm_num,by linarith [ent10.1],by linarith [lg25.2,lg26.2,lg27.2],
    by linarith [ent8.2,ent10.2],by linarith [ent8.2]⟩

theorem shared_full_capacity :
    let x : ℝ := 0.088
    let y : ℝ := 0.0265
    let a := 2*(x+y)
    x-y = 0.0615 ∧ 2*x < entropy y ∧
      lg (1+4*0.028)+a*(1-lg (1+2*0.028))+x*lg (4/0.028) < 1-1/10000 ∧
      a+entropy x + entropy y + 2*y < 1-1/10000 ∧
      a+entropy x + 2*x < 1-1/10000 ∧ x < 0.995*0.165*(1-a-x) := by
  dsimp only
  refine ⟨by norm_num,by linarith [ent14.1],by linarith [lg28.2,lg29.1,lg30.2],
    by linarith [ent12.2,ent14.2],by linarith [ent12.2],by norm_num⟩

theorem shared_filtered_capacity :
    let x : ℝ := 0.1025
    let y : ℝ := 0.0292
    let a := 2*(x+y)
    x = 41/400 ∧ y = 73/2500 ∧ x-y = 0.0733 ∧
      x*lg ((1+0.6573)*(1+0.6573^2)/0.6573) < entropy y ∧
      lg (1+4*0.0283)+a*(1-lg (1+2*0.0283))+
        x*lg ((1+0.0693/0.0283)*(1+0.0693^2/0.0283)/0.0693) < 1-1/10000 ∧
      a+entropy x + entropy y + 2*y < 1-1/10000 ∧
      a+entropy x + 2*x < 1-1/10000 ∧ x < 0.995*0.165*(1-a-x) := by
  dsimp only
  refine ⟨by norm_num,by norm_num,by norm_num,by linarith [lg34.2,ent18.1],
    by linarith [lg31.2,lg32.1,lg33.2],by linarith [ent16.2,ent18.2],
    by linarith [ent16.2],by norm_num⟩

end RhoFloor.Track90
