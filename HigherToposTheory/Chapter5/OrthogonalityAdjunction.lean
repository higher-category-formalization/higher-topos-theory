module

public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
public import HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.UndercategoryRelativeTrivialFibration
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import all HigherToposTheory.Chapter5.FactorizationSystems

/-!
# Orthogonality across an adjunction

[HTT Remark 5.2.8.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=390)
(April 2017, printed p. 372).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (stdSimplex_hom_ext_on_vertices)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

local notation "I" => (Δ[1] : SSet)
local notation "P" => (Δ[0] : SSet)
local notation "J" => HigherToposTheory.simplicialJoin
local notation "jl" => HigherToposTheory.simplicialJoinInl
local notation "jr" => HigherToposTheory.simplicialJoinInr
local notation "jm" => HigherToposTheory.simplicialJoinBifunctor.map

private abbrev color (A : SSet.{u}) (i : Fin 2) : A ⟶ I :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

private abbrev point (A : SSet.{u}) : A ⟶ P := stdSimplex.isTerminalObj₀.from A

private theorem join_color_ext {A B : SSet.{u}} {c d : J A B ⟶ I}
    (hl : jl A B ≫ c = jl A B ≫ d) (hr : jr A B ≫ c = jr A B ≫ d) : c = d := by
  apply stdSimplex_hom_ext_on_vertices
  intro z
  rcases simplicialJoin_vertex_mem_range A B z with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) v
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋0⦌)) v

private abbrev separator (A B : SSet.{u}) : J A B ⟶ I :=
  LeanFormalizations.Quasicategories.simplicialJoinColor A B

private theorem separator_right (A B : SSet.{u}) : jr A B ≫ separator A B = color B 1 := by
  change LeanFormalizations.Quasicategories.simplicialJoinInr A B ≫
    LeanFormalizations.Quasicategories.simplicialJoinColor A B = _
  rw [LeanFormalizations.Quasicategories.simplicialJoinInr_color, stdSimplex.δ_zero_eq_const,
    SSet.comp_const]

private def joinColor {A B : SSet.{u}} (b : B ⟶ I) : J A B ⟶ I :=
  jm (point A ×ₘ b) ≫ (simplicialJoinStdIso 0 1).hom ≫ stdSimplex.σ (0 : Fin 2)

@[reassoc]
private theorem joinColor_left {A B : SSet.{u}} (b : B ⟶ I) :
    jl A B ≫ joinColor b = color A 0 := by
  rw [joinColor, reassoc_of% simplicialJoinInl_naturality, reassoc_of% simplicialJoinStdIso_inl]
  have h : (stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) :
      P ⟶ Δ[2]) ≫ stdSimplex.σ (0 : Fin 2) = stdSimplex.δ (1 : Fin 2) := by
    simp only [CosimplicialObject.σ, CosimplicialObject.δ, ← Functor.map_comp]
    congr 1
    apply SimplexCategory.Hom.ext_zero_left
    rfl
  rw [h]
  simpa only [Category.comp_id, SSet.comp_const, edgeSource, edgeTarget, NatTrans.id_app, ConcreteCategory.id_apply] using
    congrArg (point A ≫ ·) (delta_one_comp_eq_const_edgeSource (𝟙 (I : SSet.{u})))

@[reassoc]
private theorem joinColor_right {A B : SSet.{u}} (b : B ⟶ I) : jr A B ≫ joinColor b = b := by
  rw [joinColor, reassoc_of% simplicialJoinInr_naturality, reassoc_of% simplicialJoinStdIso_inr]
  have h : (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) :
      I ⟶ Δ[2]) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 I := by
    rw [CosimplicialObject.σ, ← Functor.map_comp, ← SSet.stdSimplex.map_id]
    congr 1
    exact SimplexCategory.Hom.ext_one_left _ _ rfl rfl
  rw [h, Category.comp_id]

private theorem mono_jr (A B : SSet.{u}) : Mono (jr A B) := by
  exact (LeanFormalizations.Quasicategories.isPullback_simplicialJoinInr_color A B).mono_fst_of_mono

open CartesianIntervalCorrespondence in
private theorem range_jr {A B : SSet.{u}} :
    Subcomplex.range (jr A B) = final.preimage (separator A B) := by
  apply le_antisymm
  · rw [← Subcomplex.image_top, Subcomplex.image_le_iff, ← Subcomplex.preimage_comp]
    simp only [separator_right]
    change ⊤ ≤ colored (Over.mk (color B 1))
    rw [colored_one B]
  · have hs := LeanFormalizations.Quasicategories.isPullback_simplicialJoinInr_color A B
    let h := (stdSimplex.faceSingletonIso (1 : Fin 2)).hom
    have hw : h ≫ final.ι = (stdSimplex.δ (0 : Fin 2) : P ⟶ I) := by
      exact stdSimplex.faceSingletonIso_one_hom_comp_ι_eq_δ
    let a := final.preimageIsoPullback (separator A B)
    let ai := a.hom ≫ pullback.snd (separator A B) final.ι ≫ (stdSimplex.faceSingletonIso (1 : Fin 2)).inv
    have hh : (final.preimage (separator A B)).ι ≫ separator A B = ai ≫ stdSimplex.δ (0 : Fin 2) := by
      dsimp only [ai]
      rw [← hw]
      simp only [Category.assoc, h, Iso.inv_hom_id_assoc]
      rw [← pullback.condition, ← Category.assoc, Subcomplex.preimageIsoPullback_hom_fst]
    let l := hs.lift _ _ hh
    have hl : l ≫ jr A B = (final.preimage (separator A B)).ι := hs.lift_fst _ _ _
    calc
      final.preimage (separator A B) = Subcomplex.range (final.preimage (separator A B)).ι :=
        (Subfunctor.range_ι _).symm
      _ = Subcomplex.range (l ≫ jr A B) := congrArg Subcomplex.range hl.symm
      _ ≤ Subcomplex.range (jr A B) := by
        rw [Subcomplex.range_comp]
        exact Subcomplex.image_le_range _ _

open CartesianIntervalCorrespondence in
private theorem colored_le_range_jr {A B : SSet.{u}} {b : J A B ⟶ I}
    (hl : jl A B ≫ b = color A 0) : colored (Over.mk b) ≤ Subcomplex.range (jr A B) := by
  rw [range_jr]
  rintro ⟨⟨n⟩⟩ z hz
  change b.app (op ⦋n⦌) z ∈ final.obj (op ⦋n⦌) at hz
  change (separator A B).app (op ⦋n⦌) z ∈ final.obj (op ⦋n⦌)
  let d := op ⦋n⦌
  rw [stdSimplex.mem_face_iff] at hz ⊢
  intro i
  let v : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop i
  have eval (q : J A B ⟶ I) :
      q.app d z i = q.app (op ⦋0⦌) ((J A B).map v.op z) 0 := by
    exact (congrArg (fun x : (I : SSet.{u}) _⦋0⦌ ↦ x 0)
      (ConcreteCategory.congr_hom (q.naturality v.op) z)).symm
  have hz' := hz i
  change b.app d z i ∈ ({1} : Finset (Fin 2)) at hz'
  rw [eval b, Finset.mem_singleton] at hz'
  change (separator A B).app d z i ∈ ({1} : Finset (Fin 2))
  rw [eval, Finset.mem_singleton]
  rcases simplicialJoin_vertex_mem_range A B ((J A B).map v.op z) with ⟨a, ha⟩ | ⟨a, ha⟩
  · rw [← ha] at hz'
    exact False.elim (by
      have he := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) a
      exact (by decide : (0 : Fin 2) ≠ 1) ((congrArg (fun x : I _⦋0⦌ ↦ x 0) he).symm.trans hz'))
  · rw [← ha]
    exact congrArg (fun x : I _⦋0⦌ ↦ x 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (separator_right A B) (op ⦋0⦌)) a)

open CartesianIntervalCorrespondence in
private theorem isIso_coloredMap_jr {A B : SSet.{u}} (b : J A B ⟶ I)
    (hl : jl A B ≫ b = color A 0) :
    IsIso (coloredMap (diagramOver (jr A B) b)) := by
  let := mono_jr A B
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun d ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩)
  · intro x y h
    apply Subtype.ext
    apply (mono_iff_injective ((jr A B).app d)).1 inferInstance
    exact congrArg Subtype.val h
  · intro y
    obtain ⟨x, hx⟩ := colored_le_range_jr hl d y.property
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    change b.app d ((jr A B).app d x) ∈ final.obj d
    rw [hx]
    exact y.property

private abbrev JoinDiagrams {A B X : SSet.{u}} (a : A ⟶ X) (b : B ⟶ X) :=
  { k : J A B ⟶ X // jl A B ≫ k = a ∧ jr A B ≫ k = b }

open CartesianIntervalCorrespondence in
private theorem joinDiagrams_bijective {C D A B : SSet.{u}} (G : D ⟶ C)
    {a : A ⟶ (correspondence G).total} {b : B ⟶ (correspondence G).total}
    (ha : a ≫ (correspondence G).projection = color A 0) :
    Function.Bijective (fun k : JoinDiagrams a b ↦
      (⟨k.val ≫ sourceCoordinate G,
        by rw [← Category.assoc, k.property.1],
        by rw [← Category.assoc, k.property.2]⟩ :
          JoinDiagrams (a ≫ sourceCoordinate G) (b ≫ sourceCoordinate G))) := by
  let M := correspondence G
  let c := joinColor (A := A) (b ≫ M.projection)
  let A' : Over I := Over.mk (color A 0)
  let B' : Over I := Over.mk (jr A B ≫ c)
  let X : Over I := Over.mk c
  let i : A' ⟶ X := Over.homMk (jl A B) (joinColor_left _)
  let j : B' ⟶ X := diagramOver (jr A B) c
  let a' : A' ⟶ totalOver G := Over.homMk a ha
  let b' : B' ⟶ totalOver G := Over.homMk b (joinColor_right _).symm
  have hj : IsIso (coloredMap j) := by
    exact isIso_coloredMap_jr c (joinColor_left _)
  have over (k : JoinDiagrams a b) : k.val ≫ M.projection = c := by
    apply join_color_ext
    · rw [← Category.assoc, k.property.1, ha, joinColor_left]
    · rw [← Category.assoc, k.property.2, joinColor_right]
  let mkOver (k : JoinDiagrams a b) : X ⟶ totalOver G := Over.homMk k.val (over k)
  have right (k : JoinDiagrams a b) : j ≫ mkOver k = b' :=
    Over.OverMorphism.ext k.property.2
  constructor
  · intro k l h
    suffices mkOver k = mkOver l from
      Subtype.ext (congrArg (fun p : X ⟶ totalOver G ↦ p.left) this)
    apply probeEquiv_ext
    · simp only [probeEquiv_base_eq_comp_sourceCoordinate]
      exact congrArg Subtype.val h
    · apply (cancel_epi (coloredMap j)).1
      rw [← probeEquiv_precomp_label, ← probeEquiv_precomp_label, right, right]
  · intro k
    let label := inv (coloredMap j) ≫ (probeEquiv G B' b').label
    have hc : (colored X).ι ≫ k.val = label ≫ G := by
      apply (cancel_epi (coloredMap j)).1
      rw [coloredMap_ι_assoc]
      change (colored B').ι ≫ jr A B ≫ k.val = coloredMap j ≫ label ≫ G
      rw [k.property.2]
      dsimp only [label]
      rw [Category.assoc, IsIso.hom_inv_id_assoc]
      change (colored B').ι ≫ b'.left ≫ sourceCoordinate G = _
      simpa only [probeEquiv_base_eq_comp_sourceCoordinate] using (probeEquiv G B' b').comm
    let h := (probeEquiv G X).symm ⟨k.val, label, hc⟩
    have hprobe : probeEquiv G X h = ⟨k.val, label, hc⟩ := Equiv.apply_symm_apply ..
    have hbase : h.left ≫ sourceCoordinate G = k.val := by
      rw [← probeEquiv_base_eq_comp_sourceCoordinate, hprobe]
    have hleft : i ≫ h = a' := by
      apply probeEquiv_ext
      · rw [probeEquiv_precomp_base, hprobe, probeEquiv_base_eq_comp_sourceCoordinate]
        exact k.property.1
      · apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        rintro ⟨x, hx⟩
        have hzero : colored A' = ⊥ := colored_zero A
        rw [hzero] at hx
        exact False.elim hx
    have hright : j ≫ h = b' := by
      apply probeEquiv_ext
      · rw [probeEquiv_precomp_base, hprobe, probeEquiv_base_eq_comp_sourceCoordinate]
        exact k.property.2
      · rw [probeEquiv_precomp_label, hprobe]
        exact IsIso.hom_inv_id_assoc ..
    exact ⟨⟨h.left, congrArg (fun p : A' ⟶ totalOver G ↦ p.left) hleft,
      congrArg (fun p : B' ⟶ totalOver G ↦ p.left) hright⟩, Subtype.ext hbase⟩

private abbrev Under (a : (P : SSet.{u}) ⟶ X) := simplicialUndercategory a
private abbrev pr (a : (P : SSet.{u}) ⟶ X) := simplicialUndercategoryProjection a

private def underMap {X Y : SSet.{u}} (s : X ⟶ Y) (a : P ⟶ X) :
    Under a ⟶ Under (a ≫ s) :=
  simplicialUndercategoryChange a (𝟙 P) s (Category.id_comp _)

private theorem underMap_probe {X Y T : SSet.{u}} (s : X ⟶ Y) (a : P ⟶ X)
    (t : T ⟶ Under a) :
    (simplicialUndercategoryHomEquiv (a ≫ s) T (t ≫ underMap s a)).val =
      (simplicialUndercategoryHomEquiv a T t).val ≫ s := by
  simp only [underMap, simplicialUndercategoryHomEquiv_change, ← prod_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

@[reassoc]
private theorem underMap_pr {X Y : SSet.{u}} (s : X ⟶ Y) (a : P ⟶ X) :
    underMap s a ≫ pr (a ≫ s) = pr a ≫ s :=
  simplicialUndercategoryChange_projection a (𝟙 P) s (Category.id_comp _)

private abbrev UnderLift {X K : SSet.{u}} (a : P ⟶ X) (b : K ⟶ X) :=
  { t : K ⟶ Under a // t ≫ pr a = b }

private def underLiftMap {X Y K : SSet.{u}} (s : X ⟶ Y) {a : P ⟶ X} {b : K ⟶ X}
    (t : UnderLift a b) : UnderLift (a ≫ s) (b ≫ s) :=
  ⟨t.val ≫ underMap s a, by rw [Category.assoc, underMap_pr, ← Category.assoc, t.property]⟩

private def underLiftEquiv {X K : SSet.{u}} (a : P ⟶ X) (b : K ⟶ X) :
    UnderLift a b ≃ JoinDiagrams a b where
  toFun t := ⟨_, (simplicialUndercategoryHomEquiv a K t.val).property,
    (simplicialUndercategoryProjection_homEquiv a t.val).symm.trans t.property⟩
  invFun t := ⟨(simplicialUndercategoryHomEquiv a K).symm ⟨t.val, t.property.1⟩, by
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact t.property.2⟩
  left_inv t := Subtype.ext (Equiv.symm_apply_apply ..)
  right_inv t := by
    apply Subtype.ext
    exact congrArg (fun q : {q : J P K ⟶ X // jl P K ≫ q = a} ↦ q.val)
      ((simplicialUndercategoryHomEquiv a K).apply_symm_apply
      ⟨t.val, t.property.1⟩)

open CartesianIntervalCorrespondence in
private theorem underLiftMap_bijective {C D K : SSet.{u}} (G : D ⟶ C)
    {a : P ⟶ (correspondence G).total} (ha : a ≫ (correspondence G).projection = color P 0)
    (b : K ⟶ (correspondence G).total) :
    Function.Bijective (underLiftMap (sourceCoordinate G) (a := a) (b := b)) := by
  let s := sourceCoordinate G
  have h := (underLiftEquiv (a ≫ s) (b ≫ s)).symm.bijective.comp
    ((joinDiagrams_bijective G (b := b) ha).comp (underLiftEquiv a b).bijective)
  convert h using 1
  funext t
  apply (underLiftEquiv (a ≫ s) (b ≫ s)).injective
  change underLiftEquiv _ _ (underLiftMap s t) = underLiftEquiv _ _ ((underLiftEquiv _ _).symm _)
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact underMap_probe s a t.val

private def fiberMap {X Y K : SSet.{u}} (s : X ⟶ Y) (b : K ⟶ X) (x : P ⟶ X) :
    simplicialOvercategoryFiber b x ⟶ simplicialOvercategoryFiber (b ≫ s) (x ≫ s) :=
  simplicialOvercategoryFiberChange b (𝟙 K) s (Category.id_comp _) x

private theorem fiberMap_probe {X Y K T : SSet.{u}} (s : X ⟶ Y) (b : K ⟶ X) (x : P ⟶ X)
    (t : T ⟶ simplicialOvercategoryFiber b x) :
    (simplicialOvercategoryFiberHomEquiv (b ≫ s) (x ≫ s) T (t ≫ fiberMap s b x)).val =
      (simplicialOvercategoryFiberHomEquiv b x T t).val ≫ s := by
  rw [simplicialOvercategoryFiberHomEquiv_val, simplicialOvercategoryFiberHomEquiv_val,
    Category.assoc, fiberMap, simplicialOvercategoryFiberChange_fst, ← Category.assoc,
    simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]

@[reassoc]
private theorem fiberMap_restrict {X Y K L : SSet.{u}} (s : X ⟶ Y) (b : K ⟶ X) (x : P ⟶ X)
    (k : L ⟶ K) :
    fiberMap s b x ≫ simplicialOvercategoryFiberRestrict k (Category.assoc ..).symm (x ≫ s) =
      simplicialOvercategoryFiberRestrict k rfl x ≫ fiberMap s (k ≫ b) x := by
  apply (simplicialOvercategoryFiberHomEquiv ((k ≫ b) ≫ s) (x ≫ s) _).injective
  apply Subtype.ext
  have h₁ := fiberMap_probe s b x (𝟙 _)
  have h₂ := simplicialOvercategoryFiberHomEquiv_restrict k rfl x
    (𝟙 (simplicialOvercategoryFiber b x))
  rw [Category.id_comp] at h₁ h₂
  rw [simplicialOvercategoryFiberHomEquiv_restrict, fiberMap_probe, h₁, h₂, Category.assoc]

private def joinDiagramMap {X Y A B : SSet.{u}} (s : X ⟶ Y) {a : A ⟶ X} {b : B ⟶ X}
    (k : JoinDiagrams a b) : JoinDiagrams (a ≫ s) (b ≫ s) :=
  ⟨k.val ≫ s, by rw [← Category.assoc, k.property.1], by rw [← Category.assoc, k.property.2]⟩

open CartesianIntervalCorrespondence in
private theorem underJoinDiagrams_bijective {C D A B : SSet.{u}} (G : D ⟶ C)
    {a : P ⟶ (correspondence G).total} (ha : a ≫ (correspondence G).projection = color P 0)
    {x : A ⟶ Under a} (hx : x ≫ pr a ≫ (correspondence G).projection = color A 0)
    (q : B ⟶ Under a) :
    Function.Bijective (joinDiagramMap (underMap (sourceCoordinate G) a) (a := x) (b := q)) := by
  let s := sourceCoordinate G
  let m := underMap s a
  let h := joinDiagrams_bijective G (b := q ≫ pr a) ((Category.assoc ..).trans hx)
  have pr_eq (t : J A B ⟶ Under a) : (t ≫ pr a) ≫ s = (t ≫ m) ≫ pr (a ≫ s) := by
    rw [Category.assoc, Category.assoc, underMap_pr]
  constructor
  · intro t₁ t₂ he
    have he' : t₁.val ≫ m = t₂.val ≫ m := congrArg Subtype.val he
    have hp : t₁.val ≫ pr a = t₂.val ≫ pr a := by
      have hh := h.1 (a₁ := joinDiagramMap (pr a) t₁) (a₂ := joinDiagramMap (pr a) t₂)
        (Subtype.ext (show (t₁.val ≫ pr a) ≫ s = (t₂.val ≫ pr a) ≫ s by rw [pr_eq, pr_eq, he']))
      exact congrArg (fun v : JoinDiagrams (x ≫ pr a) (q ≫ pr a) ↦ v.val) hh
    apply Subtype.ext
    have hu := (underLiftMap_bijective G ha (t₂.val ≫ pr a)).1
      (a₁ := ⟨t₁.val, hp⟩) (a₂ := ⟨t₂.val, rfl⟩) (Subtype.ext he')
    exact congrArg (fun t : UnderLift a (t₂.val ≫ pr a) ↦ t.val) hu
  · intro t
    let v : JoinDiagrams ((x ≫ pr a) ≫ s) ((q ≫ pr a) ≫ s) :=
      ⟨t.val ≫ pr (a ≫ s), by rw [← Category.assoc, t.property.1, Category.assoc,
        underMap_pr, Category.assoc], by
        rw [← Category.assoc, t.property.2, Category.assoc, underMap_pr, Category.assoc]⟩
    obtain ⟨w, hw⟩ := h.2 v
    have hw' : w.val ≫ s = t.val ≫ pr (a ≫ s) := congrArg Subtype.val hw
    obtain ⟨l, hl⟩ := (underLiftMap_bijective G ha w.val).2 ⟨t.val, hw'.symm⟩
    have hl' : l.val ≫ m = t.val := congrArg Subtype.val hl
    have fac {E : SSet.{u}} (i : E ⟶ J A B) (e : E ⟶ Under a)
        (hi : i ≫ w.val = e ≫ pr a) (he : i ≫ t.val = e ≫ m) : i ≫ l.val = e := by
      have hlp : (i ≫ l.val) ≫ pr a = e ≫ pr a := by
        rw [Category.assoc, l.property, hi]
      have hh := (underLiftMap_bijective G ha (e ≫ pr a)).1
        (a₁ := ⟨i ≫ l.val, hlp⟩) (a₂ := ⟨e, rfl⟩)
        (Subtype.ext (show (i ≫ l.val) ≫ m = e ≫ m by rw [Category.assoc, hl', he]))
      exact congrArg Subtype.val hh
    exact ⟨⟨l.val, fac _ _ w.property.1 t.property.1, fac _ _ w.property.2 t.property.2⟩,
      Subtype.ext hl'⟩

open CartesianIntervalCorrespondence in
private theorem isIso_underFiberMap {C D K : SSet.{u}} (G : D ⟶ C)
    {a : P ⟶ (correspondence G).total} (ha : a ≫ (correspondence G).projection = color P 0)
    {x : P ⟶ Under a} (hx : x ≫ pr a ≫ (correspondence G).projection = color P 0)
    (q : K ⟶ Under a) :
    IsIso (fiberMap (underMap (sourceCoordinate G) a) q x) := by
  let s := underMap (sourceCoordinate G) a
  apply (isIso_iff_yoneda_map_bijective _).2
  intro T
  let e := simplicialOvercategoryFiberHomEquiv q x T
  let e' := simplicialOvercategoryFiberHomEquiv (q ≫ s) (x ≫ s) T
  change Function.Bijective (fun t ↦ t ≫ fiberMap s q x)
  have h := e'.symm.bijective.comp
    ((underJoinDiagrams_bijective G ha (x := point T ≫ x) (by
      rw [Category.assoc, hx, SSet.comp_const]) q).comp e.bijective)
  convert h using 1
  funext t
  apply e'.injective
  change e' (t ≫ fiberMap s q x) = e' (e'.symm _)
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact fiberMap_probe s q x t

private abbrev leftVertex {X : SSet.{u}} (f : I ⟶ X) : P ⟶ X :=
  SSet.const (edgeSource f)

private abbrev rightVertexUnder {X : SSet.{u}} (f : I ⟶ X) : P ⟶ Under (leftVertex f) :=
  SSet.const (edgeToUndercategoryVertex f)

private theorem leftVertex_comp {X Y : SSet.{u}} (s : X ⟶ Y) (f : I ⟶ X) :
    leftVertex f ≫ s = leftVertex (f ≫ s) := SSet.const_comp _ _

private theorem rightVertexUnder_probe {X : SSet.{u}} (f : I ⟶ X) :
    (simplicialUndercategoryHomEquiv (leftVertex f) P (rightVertexUnder f)).val =
      (simplicialJoinStdIso 0 0).hom ≫ f := by
  unfold rightVertexUnder
  rw [← SSet.yonedaEquiv_symm_zero, ← simplicialUndercategoryVertexEquiv_apply_val,
    edgeToUndercategoryVertex, Equiv.apply_symm_apply]

private theorem rightVertexUnder_pr {X : SSet.{u}} (f : I ⟶ X) :
    rightVertexUnder f ≫ pr (leftVertex f) = stdSimplex.δ (0 : Fin 2) ≫ f := by
  rw [simplicialUndercategoryProjection_homEquiv, rightVertexUnder_probe,
    ← Category.assoc, simplicialJoinInr_joinStdIso00]

/-- Postcomposition in the undercategory at the original source of an edge. -/
def orthogonalitySourceSliceMap {X Y : SSet.{u}} (s : X ⟶ Y) (f : I ⟶ X) :
    simplicialUndercategory (SSet.const (edgeSource f) : P ⟶ X) ⟶
      simplicialUndercategory (SSet.const (edgeSource (f ≫ s)) : P ⟶ Y) :=
  simplicialUndercategoryChange (leftVertex f) (𝟙 P) s ((Category.id_comp _).trans (leftVertex_comp s f))

@[reassoc]
theorem orthogonalitySourceSliceMap_projection {X Y : SSet.{u}} (s : X ⟶ Y) (f : I ⟶ X) :
    orthogonalitySourceSliceMap s f ≫
        simplicialUndercategoryProjection (SSet.const (edgeSource (f ≫ s)) : P ⟶ Y) =
      simplicialUndercategoryProjection (SSet.const (edgeSource f)) ≫ s :=
  simplicialUndercategoryChange_projection (leftVertex f) (𝟙 P) s
    ((Category.id_comp _).trans (leftVertex_comp s f))

@[reassoc]
theorem orthogonalitySourceSliceMap_vertex {X Y : SSet.{u}} (s : X ⟶ Y) (f : I ⟶ X) :
    (SSet.const (edgeToUndercategoryVertex f) : P ⟶ _) ≫ orthogonalitySourceSliceMap s f =
      SSet.const (edgeToUndercategoryVertex (f ≫ s)) := by
  apply (simplicialUndercategoryHomEquiv (leftVertex (f ≫ s)) P).injective
  apply Subtype.ext
  change (simplicialUndercategoryHomEquiv _ _ (rightVertexUnder f ≫
    orthogonalitySourceSliceMap s f)).val = _
  rw [orthogonalitySourceSliceMap, simplicialUndercategoryHomEquiv_change,
    ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, rightVertexUnder_probe,
    rightVertexUnder_probe, Category.assoc]

/-- The original postcomposition map on the strict overcategory fibers used in
the orthogonality test. This also applies to the restriction at either vertex
of the original right edge. -/
def orthogonalityFiberMap {X Y K : SSet.{u}} (s : X ⟶ Y) (f : I ⟶ X)
    (q : K ⟶ simplicialUndercategory (SSet.const (edgeSource f) : P ⟶ X)) :
    simplicialOvercategoryFiber q (SSet.const (edgeToUndercategoryVertex f)) ⟶
      simplicialOvercategoryFiber (q ≫ orthogonalitySourceSliceMap s f)
        (SSet.const (edgeToUndercategoryVertex (f ≫ s))) :=
  fiberMap (orthogonalitySourceSliceMap s f) q (rightVertexUnder f) ≫
    eqToHom (congrArg (simplicialOvercategoryFiber (q ≫ orthogonalitySourceSliceMap s f))
      (orthogonalitySourceSliceMap_vertex s f))

open CartesianIntervalCorrespondence in
/-- For the canonical right interval correspondence, the source coordinate
induces an isomorphism on each actual strict fiber used to test orthogonality.
The free join parameter is arbitrary, and the right diagram is carried by
postcomposition in the source undercategory. -/
theorem isIso_orthogonalityFiberMap_sourceCoordinate {C D K : SSet.{u}} (G : D ⟶ C)
    (f : I ⟶ C) (q : K ⟶ simplicialUndercategory
      (SSet.const (edgeSource (f ≫ (correspondence G).sourceInclusion)) : P ⟶ _)) :
    IsIso (orthogonalityFiberMap (sourceCoordinate G) (f ≫ (correspondence G).sourceInclusion) q) := by
  let e := f ≫ (correspondence G).sourceInclusion
  have he : e ≫ (correspondence G).projection = color I 0 := by
    rw [Category.assoc, sourceInclusion_over, SSet.comp_const]
  have h₀ : leftVertex e ≫ (correspondence G).projection = color P 0 := by
    unfold leftVertex
    rw [← delta_one_comp_eq_const_edgeSource, Category.assoc, he, SSet.comp_const]
  have h₁ : rightVertexUnder e ≫ pr (leftVertex e) ≫
      (correspondence G).projection = color P 0 := by
    rw [← Category.assoc, rightVertexUnder_pr, Category.assoc, he, SSet.comp_const]
  have hf {a' : P ⟶ C} (h : leftVertex e ≫ sourceCoordinate G = a') :
      IsIso (fiberMap (simplicialUndercategoryChange (leftVertex e) (𝟙 P) (sourceCoordinate G)
        ((Category.id_comp _).trans h)) q (rightVertexUnder e)) := by
    subst a'
    exact isIso_underFiberMap G h₀ h₁ q
  have h : IsIso (fiberMap (orthogonalitySourceSliceMap (sourceCoordinate G)
      (f ≫ (correspondence G).sourceInclusion)) q (rightVertexUnder _)) :=
    hf (leftVertex_comp (sourceCoordinate G) e)
  unfold orthogonalityFiberMap
  exact IsIso.comp_isIso

private theorem fiberMap_top {X Y : SSet.{u}} (s : X ⟶ Y) (q : I ⟶ X) (x : P ⟶ X)
    {z : P ⟶ Y} (hz : x ≫ s = z) :
    (fiberMap s q x ≫ eqToHom (congrArg (simplicialOvercategoryFiber (q ≫ s)) hz)) ≫
        cartesianEdgeFiberSquareTop (q ≫ s) z =
      cartesianEdgeFiberSquareTop q x ≫
        (fiberMap s (stdSimplex.δ (0 : Fin 2) ≫ q) x ≫
          eqToHom (congrArg (simplicialOvercategoryFiber ((stdSimplex.δ (0 : Fin 2) ≫ q) ≫ s)) hz)) ≫
        eqToHom (congrArg (fun p ↦ simplicialOvercategoryFiber p z) (Category.assoc ..)) := by
  subst z
  simp only [eqToHom_refl, Category.comp_id]
  exact (cartesianEdgeFiberSquareTop_comp_simplicialOvercategoryFiberChange s q x).symm

/-- The map on the bottom of the orthogonality test, with the restriction
viewed as the final face of the image of the right edge. -/
def orthogonalityTargetFiberMap {X Y : SSet.{u}} (s : X ⟶ Y) (f : I ⟶ X)
    (q : I ⟶ simplicialUndercategory (SSet.const (edgeSource f) : P ⟶ X)) :
    simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ q)
        (SSet.const (edgeToUndercategoryVertex f)) ⟶
      simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ (q ≫ orthogonalitySourceSliceMap s f))
        (SSet.const (edgeToUndercategoryVertex (f ≫ s))) :=
  orthogonalityFiberMap s f (stdSimplex.δ (0 : Fin 2) ≫ q) ≫
    eqToHom (congrArg (fun p ↦ simplicialOvercategoryFiber p
      (SSet.const (edgeToUndercategoryVertex (f ≫ s)))) (Category.assoc ..))

/-- The comparison on lifting data commutes with restriction to the target of the
original right edge. -/
theorem orthogonalityFiberMap_target {X Y : SSet.{u}} (s : X ⟶ Y) (f : I ⟶ X)
    (q : I ⟶ simplicialUndercategory (SSet.const (edgeSource f) : P ⟶ X)) :
    orthogonalityFiberMap s f q ≫ cartesianEdgeFiberSquareTop
        (q ≫ orthogonalitySourceSliceMap s f) (SSet.const (edgeToUndercategoryVertex (f ≫ s))) =
      cartesianEdgeFiberSquareTop q (SSet.const (edgeToUndercategoryVertex f)) ≫
        orthogonalityTargetFiberMap s f q :=
  fiberMap_top (orthogonalitySourceSliceMap s f) q (rightVertexUnder f)
    (orthogonalitySourceSliceMap_vertex s f)

/-- The strict lifting spaces of a square and its image are isomorphic when
the maps on the two slice fibers are isomorphisms. The map on a probe takes
its filling to the image under `orthogonalityFiberMap`. -/
def orthogonalityLiftingSpaceIso {X Y : SSet.{u}} (s : X ⟶ Y) (f : I ⟶ X)
    (q : I ⟶ simplicialUndercategory (SSet.const (edgeSource f) : P ⟶ X))
    [IsIso (orthogonalityFiberMap s f q)] [IsIso (orthogonalityTargetFiberMap s f q)]
    (t : P ⟶ simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ q)
      (SSet.const (edgeToUndercategoryVertex f))) :
    pullback (cartesianEdgeFiberSquareTop q (SSet.const (edgeToUndercategoryVertex f))) t ≅
      pullback (cartesianEdgeFiberSquareTop (q ≫ orthogonalitySourceSliceMap s f)
        (SSet.const (edgeToUndercategoryVertex (f ≫ s)))) (t ≫ orthogonalityTargetFiberMap s f q) :=
  ((IsPullback.of_hasPullback _ _).paste_horiz
    (IsPullback.of_horiz_isIso ⟨orthogonalityFiberMap_target s f q⟩)).isoPullback

/-- The comparison of lifting spaces preserves the filling of each probe. -/
@[reassoc]
theorem orthogonalityLiftingSpaceIso_hom_fst {X Y : SSet.{u}} (s : X ⟶ Y) (f : I ⟶ X)
    (q : I ⟶ simplicialUndercategory (SSet.const (edgeSource f) : P ⟶ X))
    [IsIso (orthogonalityFiberMap s f q)] [IsIso (orthogonalityTargetFiberMap s f q)]
    (t : P ⟶ simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ q)
      (SSet.const (edgeToUndercategoryVertex f))) :
    (orthogonalityLiftingSpaceIso s f q t).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ orthogonalityFiberMap s f q :=
  IsPullback.isoPullback_hom_fst _

open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse toKanHomotopyCategory isIso_toKanHomotopyCategory_map_iff_of_kan)

private abbrev H := toKanHomotopyCategory.{u}

private theorem test_iff {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (s : X ⟶ Y) (f : I ⟶ X) (q : I ⟶ Under (leftVertex f))
    (h₁ : IsIso (H.map (orthogonalityFiberMap s f q)))
    (h₂ : IsIso (H.map (orthogonalityFiberMap s f (stdSimplex.δ (0 : Fin 2) ≫ q)))) :
    HasSimplicialHomotopyInverse (cartesianEdgeFiberSquareTop q (rightVertexUnder f)) ↔
      HasSimplicialHomotopyInverse (cartesianEdgeFiberSquareTop
        (q ≫ orthogonalitySourceSliceMap s f) (rightVertexUnder (f ≫ s))) := by
  let x := rightVertexUnder f
  let x' := rightVertexUnder (f ≫ s)
  let q' := q ≫ orthogonalitySourceSliceMap s f
  let : (Under (leftVertex f)).Quasicategory := quasicategory_simplicialUndercategory _
  let : (Under (leftVertex (f ≫ s))).Quasicategory := quasicategory_simplicialUndercategory _
  let := kanComplex_simplicialOvercategoryFiber q x
  let := kanComplex_simplicialOvercategoryFiber (stdSimplex.δ 0 ≫ q) x
  let := kanComplex_simplicialOvercategoryFiber q' x'
  let := kanComplex_simplicialOvercategoryFiber (stdSimplex.δ 0 ≫ q') x'
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, ← isIso_toKanHomotopyCategory_map_iff_of_kan]
  have w := congrArg H.map (orthogonalityFiberMap_target s f q)
  simp only [orthogonalityTargetFiberMap, Functor.map_comp] at w
  let e : simplicialOvercategoryFiber ((stdSimplex.δ (0 : Fin 2) ≫ q) ≫
      orthogonalitySourceSliceMap s f) x' ⟶ simplicialOvercategoryFiber (stdSimplex.δ 0 ≫ q') x' :=
    eqToHom (congrArg (fun p ↦ simplicialOvercategoryFiber p x') (Category.assoc ..))
  have : IsIso e := by dsimp [e]; infer_instance
  rw [← isIso_comp_right_iff (H.map (cartesianEdgeFiberSquareTop q x))
    (H.map (orthogonalityFiberMap s f (stdSimplex.δ 0 ≫ q)) ≫ H.map e),
    ← w, isIso_comp_left_iff]

private theorem trivialKanTarget_iff_homotopyInverse {X : SSet.{u}} [X.Quasicategory]
    (q : I ⟶ X) (x : P ⟶ X) :
    trivialKanFibrations (cartesianEdgeFiberSquareTop q x) ↔
      HasSimplicialHomotopyInverse (cartesianEdgeFiberSquareTop q x) := by
  let p := cartesianEdgeFiberSquareTop q x
  let := kanComplex_simplicialOvercategoryFiber q x
  let := kanComplex_simplicialOvercategoryFiber (stdSimplex.δ 0 ≫ q) x
  let : HomotopicalAlgebra.Fibration p := fibration_of_isRightFibration_of_kanComplex p
    (isRightFibration_simplicialOvercategoryFiberRestrict (stdSimplex.δ 0) rfl x)
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  refine ⟨LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms p, ?_⟩
  rintro ⟨r, ⟨h₁⟩, ⟨h₂⟩⟩
  exact LeanFormalizations.Quasicategories.rlp_monomorphisms_of_fibration_of_homotopyInverse p r h₁ h₂

/-- The original square has a contractible lifting space precisely when its
image does, whenever the two slice comparisons are isomorphisms. -/
theorem orthogonalityLiftingSpace_contractible_iff {X Y : SSet.{u}} (s : X ⟶ Y) (f : I ⟶ X)
    (q : I ⟶ simplicialUndercategory (SSet.const (edgeSource f) : P ⟶ X))
    [IsIso (orthogonalityFiberMap s f q)] [IsIso (orthogonalityTargetFiberMap s f q)]
    (t : P ⟶ simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ q)
      (SSet.const (edgeToUndercategoryVertex f))) :
    HasSimplicialHomotopyInverse (terminal.from
      (pullback (cartesianEdgeFiberSquareTop q (SSet.const (edgeToUndercategoryVertex f))) t)) ↔
      HasSimplicialHomotopyInverse (terminal.from
        (pullback (cartesianEdgeFiberSquareTop (q ≫ orthogonalitySourceSliceMap s f)
          (SSet.const (edgeToUndercategoryVertex (f ≫ s)))) (t ≫ orthogonalityTargetFiberMap s f q))) := by
  let e := orthogonalityLiftingSpaceIso s f q t
  constructor
  · intro h
    rw [← terminalIsTerminal.hom_ext (e.inv ≫ terminal.from _) (terminal.from _)]
    exact hasSimplicialHomotopyInverse_of_isIso_comp' e.inv _ h
  · intro h
    rw [← terminalIsTerminal.hom_ext (e.hom ≫ terminal.from _) (terminal.from _)]
    exact hasSimplicialHomotopyInverse_of_isIso_comp' e.hom _ h

private theorem trivialKanTarget_iff_of_isIso {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (s : X ⟶ Y) (f : I ⟶ X) (q : I ⟶ Under (leftVertex f))
    [IsIso (orthogonalityFiberMap s f q)] [IsIso (orthogonalityTargetFiberMap s f q)] :
    trivialKanFibrations (cartesianEdgeFiberSquareTop q (rightVertexUnder f)) ↔
      trivialKanFibrations (cartesianEdgeFiberSquareTop
        (q ≫ orthogonalitySourceSliceMap s f) (rightVertexUnder (f ≫ s))) := by
  exact trivialKanFibrations.arrow_mk_iso_iff
    (Arrow.isoMk (asIso (orthogonalityFiberMap s f q))
      (asIso (orthogonalityTargetFiberMap s f q))
      (orthogonalityFiberMap_target s f q))

private abbrev OrthogonalityTestsAgree {X Y : SSet.{u}} (s : X ⟶ Y) (f : I ⟶ X) :=
  ∀ q : I ⟶ Under (leftVertex f),
    trivialKanFibrations (cartesianEdgeFiberSquareTop q (rightVertexUnder f)) ↔
      trivialKanFibrations (cartesianEdgeFiberSquareTop
        (q ≫ orthogonalitySourceSliceMap s f) (rightVertexUnder (f ≫ s)))

private theorem orthogonal_test_transfer {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (s : X ⟶ Y) (f g : I ⟶ X)
    (ht : OrthogonalityTestsAgree s f)
    (h : IsOrthogonal (f ≫ s) (g ≫ s)) : IsOrthogonal f g := by
  rw [isOrthogonal_iff_trivialKanFibrations_cartesianEdgeFiberSquareTop] at h ⊢
  dsimp only at h ⊢
  intro q hq
  have hq' : (q ≫ orthogonalitySourceSliceMap s f) ≫ pr (leftVertex (f ≫ s)) = g ≫ s := by
    rw [Category.assoc, orthogonalitySourceSliceMap_projection, ← Category.assoc, hq]
  exact (ht q).2 (h _ hq')

private theorem orthogonal_test_transfer_forward {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (s : X ⟶ Y) (f g : I ⟶ X)
    (ht : OrthogonalityTestsAgree s f)
    (hl : ∀ q' : I ⟶ Under (leftVertex (f ≫ s)), q' ≫ pr (leftVertex (f ≫ s)) = g ≫ s →
      ∃ q : I ⟶ Under (leftVertex f), q ≫ pr (leftVertex f) = g ∧
        q ≫ orthogonalitySourceSliceMap s f = q')
    (h : IsOrthogonal f g) : IsOrthogonal (f ≫ s) (g ≫ s) := by
  rw [isOrthogonal_iff_trivialKanFibrations_cartesianEdgeFiberSquareTop] at h ⊢
  dsimp only at h ⊢
  intro q' hq'
  obtain ⟨q, hq, rfl⟩ := hl q' hq'
  exact (ht q).1 (h _ hq)

open CartesianIntervalCorrespondence in
private theorem isOrthogonal_correspondence {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (G : D ⟶ C) (f : I ⟶ C) (g : I ⟶ D) :
    IsOrthogonal (f ≫ (correspondence G).sourceInclusion) (g ≫ (correspondence G).targetInclusion) ↔
      IsOrthogonal f (g ≫ G) := by
  let M := correspondence G
  let s := sourceCoordinate G
  let e := f ≫ M.sourceInclusion
  let b := g ≫ M.targetInclusion
  let : InnerFibration M.projection := (isCartesianFibration_correspondence G).innerFibration
  let : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
  have he : e ≫ M.projection = color I 0 := by
    rw [Category.assoc, sourceInclusion_over, SSet.comp_const]
  have h₀ : leftVertex e ≫ M.projection = color P 0 := by
    unfold leftVertex
    rw [← delta_one_comp_eq_const_edgeSource, Category.assoc, he, SSet.comp_const]
  have hf : e ≫ s = f := by rw [Category.assoc, sourceInclusion_sourceCoordinate, Category.comp_id]
  have hg : b ≫ s = g ≫ G := by rw [Category.assoc, targetInclusion_sourceCoordinate]
  have ht : OrthogonalityTestsAgree s e := by
    intro q
    have := isIso_orthogonalityFiberMap_sourceCoordinate G f q
    have := isIso_orthogonalityFiberMap_sourceCoordinate G f (stdSimplex.δ (0 : Fin 2) ≫ q)
    have : IsIso (orthogonalityTargetFiberMap s e q) := by
      unfold orthogonalityTargetFiberMap
      exact IsIso.comp_isIso
    exact trivialKanTarget_iff_of_isIso s e q
  change IsOrthogonal e b ↔ _
  rw [← hf, ← hg]
  refine ⟨orthogonal_test_transfer_forward s e b ht ?_, orthogonal_test_transfer s e b ht⟩
  have lift {a' : P ⟶ C} (w : leftVertex e ≫ s = a')
      (q' : I ⟶ Under a') (hq' : q' ≫ pr a' = b ≫ s) :
      ∃ q : I ⟶ Under (leftVertex e), q ≫ pr (leftVertex e) = b ∧
        q ≫ simplicialUndercategoryChange (leftVertex e) (𝟙 P) s ((Category.id_comp _).trans w) = q' := by
    subst a'
    obtain ⟨q, hq⟩ := (underLiftMap_bijective G h₀ b).2 ⟨q', hq'⟩
    exact ⟨q.val, q.property, congrArg Subtype.val hq⟩
  exact lift (leftVertex_comp s e)

private theorem isIso_map_fiberMap_point {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (s : X ⟶ Y) (hs : categoricalEquivalences s) (q x : P ⟶ X) :
    IsIso (H.map (fiberMap s q x)) := by
  have h (y z : X _⦋0⦌) (q' x' : P ⟶ X) (hy : q' = SSet.const y) (hz : x' = SSet.const z) :
      IsIso (H.map (fiberMap s q' x')) := by
    subst q' x'
    let e := eqToHom (congrArg₂ simplicialOvercategoryFiber
      (SSet.const_comp (X := P) y s) (SSet.const_comp (X := P) z s))
    have w : fiberMap s (SSet.const y) (SSet.const z) ≫ e = rightMappingSpaceMap s z y := by
      apply (simplicialOvercategoryFiberHomEquiv _ _ _).injective
      apply Subtype.ext
      have transport {b b' a a' : P ⟶ Y} (hb : b = b') (ha : a = a')
          (t : rightMappingSpace z y ⟶ simplicialOvercategoryFiber b a) :
          (simplicialOvercategoryFiberHomEquiv b' a' _
              (t ≫ eqToHom (congrArg₂ simplicialOvercategoryFiber hb ha))).val =
            (simplicialOvercategoryFiberHomEquiv b a _ t).val := by
        subst b' a'
        rw [eqToHom_refl, Category.comp_id]
      dsimp only [e]
      rw [transport (SSet.const_comp y s) (SSet.const_comp z s)]
      have h₀ := fiberMap_probe s (SSet.const y) (SSet.const z) (𝟙 (rightMappingSpace z y))
      have h₁ := rightMappingSpaceMap_homEquiv s z y (𝟙 _)
      rw [Category.id_comp] at h₀ h₁
      simpa only [rightMappingSpaceHomEquiv_val] using h₀.trans (by
        simpa only [rightMappingSpaceHomEquiv_val] using h₁.symm)
    have hShared := ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse s).1 hs).2 z y
    let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z y
    let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
      (s.app (op ⦋0⦌) z) (s.app (op ⦋0⦌) y)
    have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hShared
    have : IsIso (H.map (rightMappingSpaceMap s z y)) := by
      rw [← isIso_comp_right_iff _ (H.map (rightMappingSpaceIso _ _).hom),
        ← H.map_comp, rightMappingSpaceIso_naturality, H.map_comp]
      infer_instance
    have : IsIso e := by dsimp [e]; infer_instance
    rw [← isIso_comp_right_iff _ (H.map e), ← H.map_comp, w]
    infer_instance
  exact h (SSet.yonedaEquiv q) (SSet.yonedaEquiv x) q x
    (by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply])
    (by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply])

private theorem isIso_map_fiberMap_edge {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (s : X ⟶ Y) (hs : categoricalEquivalences s) (q : I ⟶ X) (x : P ⟶ X) :
    IsIso (H.map (fiberMap s q x)) := by
  let k : (P : SSet.{u}) ⟶ I := stdSimplex.δ (1 : Fin 2)
  let t := simplicialOvercategoryFiberRestrict k (p := q) rfl x
  let t' := simplicialOvercategoryFiberRestrict k (p := q ≫ s) (Category.assoc ..).symm (x ≫ s)
  let := kanComplex_simplicialOvercategoryFiber q x
  let := kanComplex_simplicialOvercategoryFiber (q ≫ s) (x ≫ s)
  let := kanComplex_simplicialOvercategoryFiber (k ≫ q) x
  let := kanComplex_simplicialOvercategoryFiber ((k ≫ q) ≫ s) (x ≫ s)
  have ht : trivialKanFibrations t :=
    trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne k
      LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialEndpoint q x
  have ht' : trivialKanFibrations t' :=
    trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne k
      LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialEndpoint (q ≫ s) (x ≫ s)
  have ih {A B : SSet.{u}} [A.KanComplex] [B.KanComplex] {v : A ⟶ B}
      (hv : trivialKanFibrations v) : IsIso (H.map v) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan v).2
      (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms v
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ hv))
  have := ih ht
  have := ih ht'
  have := isIso_map_fiberMap_point s hs (k ≫ q) x
  rw [← isIso_comp_right_iff _ (H.map t'), ← H.map_comp, fiberMap_restrict,
    H.map_comp]
  infer_instance

private theorem sourceSliceMap_equivalence {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (s : X ⟶ Y) (hs : categoricalEquivalences s) (f : I ⟶ X) :
    categoricalEquivalences (orthogonalitySourceSliceMap s f) := by
  have h {a' : P ⟶ Y} (w : leftVertex f ≫ s = a') :
      categoricalEquivalences (simplicialUndercategoryChange (leftVertex f) (𝟙 P) s
        ((Category.id_comp _).trans w)) := by
    subst a'
    exact categoricalEquivalences_simplicialUndercategoryChange (leftVertex f) s hs
  exact h (leftVertex_comp s f)

private theorem orthoFiberMap_equivalence {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (s : X ⟶ Y) (hs : categoricalEquivalences s) (f : I ⟶ X) :
    OrthogonalityTestsAgree s f := by
  intro q
  let : (Under (leftVertex f)).Quasicategory := quasicategory_simplicialUndercategory _
  let : (Under (leftVertex (f ≫ s))).Quasicategory := quasicategory_simplicialUndercategory _
  let m := orthogonalitySourceSliceMap s f
  have hm := sourceSliceMap_equivalence s hs f
  have := isIso_map_fiberMap_edge m hm q (rightVertexUnder f)
  have := isIso_map_fiberMap_point m hm (stdSimplex.δ (0 : Fin 2) ≫ q) (rightVertexUnder f)
  rw [trivialKanTarget_iff_homotopyInverse, trivialKanTarget_iff_homotopyInverse]
  apply test_iff
  all_goals rw [orthogonalityFiberMap, Functor.map_comp]; infer_instance

private theorem underLiftMap_surjective_of_rlp {X Y K : SSet.{u}} (s : X ⟶ Y)
    (hs : (monomorphisms SSet.{u}).rlp s) (a : P ⟶ X) (b : K ⟶ X) :
    Function.Surjective (underLiftMap s (a := a) (b := b)) := by
  intro q
  let i : (⊥_ SSet.{u}) ⟶ (P : SSet.{u}) := initial.to _
  let a₀ := i ≫ a
  let d := simplicialUndercategoryChange (r := i ≫ a ≫ s) (i ≫ a) (𝟙 _) s (by simp only [Category.id_comp, Category.assoc])
  let r := simplicialUndercategoryChange a i (𝟙 X) (by rw [Category.comp_id])
  let r' := simplicialUndercategoryChange (r := i ≫ a ≫ s) (a ≫ s) i (𝟙 Y) (by rw [Category.comp_id])
  let c := simplicialUndercategoryRelativeComparison i a s
  let π := simplicialUndercategoryProjection a₀
  let π' := simplicialUndercategoryProjection (i ≫ a ≫ s)
  have : IsIso π := isIso_simplicialUndercategoryProjection_of_isInitial (initialIsInitial (C := SSet.{u})) _
  have : IsIso π' := isIso_simplicialUndercategoryProjection_of_isInitial (initialIsInitial (C := SSet.{u})) _
  have hrlp : (monomorphisms SSet.{u}).rlp c := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared i a s).2
      (LeanFormalizations.Quasicategories.rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms i a s hs)
  let l := b ≫ inv π
  have hd : d ≫ π' = π ≫ s := simplicialUndercategoryChange_projection a₀ (𝟙 _) s _
  have hr' : r' ≫ π' = pr (a ≫ s) :=
    (simplicialUndercategoryChange_projection (a ≫ s) i (𝟙 Y) _).trans (Category.comp_id _)
  have hp : l ≫ d = q.val ≫ r' := by
    apply (cancel_mono π').1
    rw [Category.assoc l, hd, Category.assoc q.val, hr']
    dsimp only [l]
    rw [Category.assoc, IsIso.inv_hom_id_assoc, q.property]
  let target := pullback.lift l q.val hp
  have sq : CommSq (initial.to (Under a)) (initial.to K) c target :=
    ⟨initialIsInitial.hom_ext _ _⟩
  obtain ⟨v⟩ := ((hrlp (initial.to K) inferInstance).sq_hasLift sq).exists_lift
  have hv : v.l ≫ c = target := v.fac_right
  have h₁ : v.l ≫ r = l := by
    have H₁ := congrArg (· ≫ pullback.fst d r') hv
    simpa only [c, r, d, r', target, Category.assoc, simplicialUndercategoryRelativeComparison_fst,
      pullback.lift_fst] using H₁
  have h₂ : v.l ≫ underMap s a = q.val := by
    have H₂ := congrArg (· ≫ pullback.snd d r') hv
    simpa only [c, underMap, d, r', target, Category.assoc, simplicialUndercategoryRelativeComparison_snd,
      pullback.lift_snd] using H₂
  have hr : r ≫ π = pr a :=
    (simplicialUndercategoryChange_projection a i (𝟙 X) _).trans (Category.comp_id _)
  have h₃ : v.l ≫ pr a = b := by
    rw [← hr, ← Category.assoc, h₁]
    dsimp only [l]
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact ⟨⟨v.l, h₃⟩, Subtype.ext h₂⟩

private theorem orthogonal_forward_of_rlp {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (s : X ⟶ Y) (hs : (monomorphisms SSet.{u}).rlp s) (f g : I ⟶ X) :
    IsOrthogonal f g → IsOrthogonal (f ≫ s) (g ≫ s) := by
  apply orthogonal_test_transfer_forward s f g
    (orthoFiberMap_equivalence s (categoricalEquivalence_of_rlp_monomorphisms hs) f)
  have lift {a' : P ⟶ Y} (w : leftVertex f ≫ s = a')
      (q' : I ⟶ Under a') (hq' : q' ≫ pr a' = g ≫ s) :
      ∃ q : I ⟶ Under (leftVertex f), q ≫ pr (leftVertex f) = g ∧
        q ≫ simplicialUndercategoryChange (leftVertex f) (𝟙 P) s ((Category.id_comp _).trans w) = q' := by
    subst a'
    obtain ⟨q, hq⟩ := underLiftMap_surjective_of_rlp s hs (leftVertex f) g ⟨q', hq'⟩
    exact ⟨q.val, q.property, congrArg Subtype.val hq⟩
  exact lift (leftVertex_comp s f)

/-- Categorical equivalences preserve and reflect orthogonality of the original
edge maps. The comparison of the two tests uses the maps on the actual join
fibers. The preservation proof lifts the right edge with its projection fixed
through the trivial Kan fibration in a retracted factorization. -/
theorem isOrthogonal_iff_of_categoricalEquivalence {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (s : X ⟶ Y) (hs : categoricalEquivalences s) (f g : I ⟶ X) :
    IsOrthogonal (f ≫ s) (g ≫ s) ↔ IsOrthogonal f g := by
  refine ⟨orthogonal_test_transfer s f g (orthoFiberMap_equivalence s hs f), ?_⟩
  intro h
  have hp : categoricalFibrations (s ≫ terminal.from Y) := by
    rw [terminal.hom_ext (s ≫ terminal.from Y) (terminal.from X)]
    exact (quasicategory_iff_categoricalFibrations_terminal_from X).1 inferInstance
  obtain ⟨W, i, r, v, hi, hie, hr, hiv, _⟩ :=
    CartesianIntervalCorrespondence.exists_retractedFactorization s (terminal.from Y) hp hs
  have hr' : categoricalFibrations r := fun _ _ m hm ↦ hr m hm.1
  let : InnerFibration r := ((categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges r).1 hr').1
  let : W.Quasicategory := quasicategory_of_innerFibration r
  have hv := categoricalEquivalences.of_precomp i v hie (hiv.symm ▸ categoricalEquivalences.id_mem _)
  have hw : IsOrthogonal ((f ≫ i) ≫ v) ((g ≫ i) ≫ v) := by
    simpa only [Category.assoc, hiv, Category.comp_id] using h
  have hW := orthogonal_test_transfer v (f ≫ i) (g ≫ i)
    (orthoFiberMap_equivalence v hv (f ≫ i)) hw
  simpa only [Category.assoc, hi] using orthogonal_forward_of_rlp r hr (f ≫ i) (g ≫ i) hW

open CartesianIntervalCorrespondence in
private theorem isOrthogonal_in_cartesianCorrespondence {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (M : IntervalCorrespondence C D)
    (hM : IsCartesianFibration M.projection) (G : D ⟶ C) (hG : M.IsAssociatedRight G)
    (f : I ⟶ C) (g : I ⟶ D) :
    IsOrthogonal (f ≫ M.sourceInclusion) (g ≫ M.targetInclusion) ↔ IsOrthogonal f (g ≫ G) := by
  obtain ⟨Q, a, b, hQ, _, ha, hb, _, _, ha₀, hb₀, ha₁, hb₁⟩ :=
    exists_commonCartesianIntervalCorrespondence M (correspondence G) G hM
      (isCartesianFibration_correspondence G) hG (isAssociatedRight G)
  let : InnerFibration M.projection := hM.innerFibration
  let : InnerFibration Q.projection := hQ.innerFibration
  let : InnerFibration (correspondence G).projection :=
    (isCartesianFibration_correspondence G).innerFibration
  let : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
  let : Q.total.Quasicategory := quasicategory_of_innerFibration Q.projection
  let : (correspondence G).total.Quasicategory := quasicategory_of_innerFibration (correspondence G).projection
  have wa := isOrthogonal_iff_of_categoricalEquivalence a ha (f ≫ Q.sourceInclusion) (g ≫ Q.targetInclusion)
  have wb := isOrthogonal_iff_of_categoricalEquivalence b hb (f ≫ Q.sourceInclusion) (g ≫ Q.targetInclusion)
  simp only [Category.assoc, ha₀, ha₁] at wa
  simp only [Category.assoc, hb₀, hb₁] at wb
  exact wa.trans (wb.symm.trans (isOrthogonal_correspondence G f g))

/-- **HTT Remark 5.2.8.7.** Orthogonality of the original edge to the right
adjoint image of an edge is equivalent to orthogonality of its left adjoint
image to that edge. The two endpoint maps of the given adjunction supply the
original whiskerings. -/
theorem QuasicategoryAdjunction.isOrthogonal_iff {C D : SSet.{u}}
    (A : QuasicategoryAdjunction C D) (F : C ⟶ D) (G : D ⟶ C)
    (hF : A.toIntervalCorrespondence.IsAssociatedLeft F)
    (hG : A.toIntervalCorrespondence.IsAssociatedRight G)
    (f : I ⟶ C) (g : I ⟶ D) :
    IsOrthogonal f (g ≫ G) ↔ IsOrthogonal (f ≫ F) g := by
  let M := A.toIntervalCorrespondence
  let : C.Quasicategory := A.sourceQuasicategory
  let : D.Quasicategory := A.targetQuasicategory
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : InnerFibration M.projection := A.cartesian.innerFibration
  let : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
  have h := isOrthogonal_in_cartesianCorrespondence M A.cartesian G hG f g
  have h' := isOrthogonal_in_cartesianCorrespondence M.opposite
    (M.isCartesianFibration_opposite_iff.2 A.cocartesian) (opFunctor.map F)
    ((M.isAssociatedRight_opposite_iff F).2 hF) (edgeOp g) (edgeOp f)
  simp only [IntervalCorrespondence.opposite_sourceInclusion, IntervalCorrespondence.opposite_targetInclusion] at h'
  have op_comp {X Y : SSet.{u}} (e : I ⟶ X) (p : X ⟶ Y) :
      edgeOp (e ≫ p) = edgeOp e ≫ opFunctor.map p := by
    rw [edgeOp, Functor.map_comp, ← Category.assoc]
    rfl
  change IsOrthogonal (edgeOp g ≫ opFunctor.map M.targetInclusion)
    (edgeOp f ≫ opFunctor.map M.sourceInclusion : I ⟶ M.total.op) ↔
      IsOrthogonal (edgeOp g) (edgeOp f ≫ opFunctor.map F) at h'
  rw [← op_comp g M.targetInclusion, ← op_comp f M.sourceInclusion, ← op_comp f F,
    isOrthogonal_op_iff, isOrthogonal_op_iff] at h'
  exact h.symm.trans h'

/-- The same transport with an existentially presented adjunction. -/
theorem IsQuasicategoryLeftAdjoint.isOrthogonal_iff {C D : SSet.{u}}
    {F : C ⟶ D} {G : D ⟶ C} (h : IsQuasicategoryLeftAdjoint F G) (f : I ⟶ C) (g : I ⟶ D) :
    IsOrthogonal f (g ≫ G) ↔ IsOrthogonal (f ≫ F) g := by
  obtain ⟨A, hF, hG⟩ := h
  exact A.isOrthogonal_iff F G hF hG f g

end

end HigherToposTheory
