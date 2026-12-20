module

public import HigherToposTheory.Chapter1.SimplicialCategoryProducts
public import HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter2.CoherentFirstFiberComparison

import LeanFormalizations.Quasicategories.EnrichedJoinExtension

/-!
# Products of coherent unstraightenings

[HTT Remark 2.2.2.12, April 2017, printed p. 78](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=96).
-/

public section

open CategoryTheory BraidedCategory EnrichedCategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open LeanFormalizations.Quasicategories (simplicialJoin simplicialJoinInl)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

namespace SimplicialPresheaf

local instance (priority := 2000) exteriorProductValueEnrichment :
    EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

private theorem eval_curry {A K Y : SSet.{u}} (f : A ⊗ K ⟶ Y)
    (d : SimplexCategoryᵒᵖ) (a : A.obj d) (k : K.obj d) :
    ((ihom.ev A).app Y).app d ⟨a, (MonoidalClosed.curry f).app d k⟩ = f.app d ⟨a, k⟩ :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (MonoidalClosed.whiskerLeft_curry_ihom_ev_app A Y f) d) ⟨a, k⟩

private abbrev rightAction {B : SmallSimplicialCategory.{u}} (F : SimplicialPresheaf B)
    (x y : B) : F.value y ⊗ (x ⟶[SSet.{u}] y) ⟶ F.value x :=
  MonoidalClosed.uncurry (F.map (op y) (op x))

private theorem action_rightAction {B : SmallSimplicialCategory.{u}} (F : SimplicialPresheaf B)
    (x y : B) (d : SimplexCategoryᵒᵖ) (m : (x ⟶[SSet.{u}] y).obj d)
    (v : (F.value y).obj d) :
    (F.action x y).app d ⟨m, v⟩ = (rightAction F x y).app d ⟨v, m⟩ := rfl

variable {B B' : SmallSimplicialCategory.{u}}
  (F : SimplicialPresheaf B) (G : SimplicialPresheaf B')

private def productEvaluation (x y : SimplicialCategoryProduct.obj B B') :
    (F.value y.1 ⊗ G.value y.2) ⊗ (x ⟶[SSet.{u}] y) ⟶ F.value x.1 ⊗ G.value x.2 :=
  lift ((fst _ _ ⊗ₘ fst _ _) ≫ rightAction F x.1 y.1)
    ((snd _ _ ⊗ₘ snd _ _) ≫ rightAction G x.2 y.2)

private theorem rightAction_identity {D : SmallSimplicialCategory.{u}}
    (P : SimplicialPresheaf D) (x : D) (d : SimplexCategoryᵒᵖ) (v : (P.value x).obj d) :
    (rightAction P x x).app d ⟨v, (eId SSet.{u} x).app d PUnit.unit⟩ = v :=
  (action_rightAction P x x d _ v).symm.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (P.action_id x) d) v)

private theorem rightAction_composition {D : SmallSimplicialCategory.{u}}
    (P : SimplicialPresheaf D) (x y z : D) (d : SimplexCategoryᵒᵖ)
    (a : (x ⟶[SSet.{u}] y).obj d) (b : (y ⟶[SSet.{u}] z).obj d)
    (v : (P.value z).obj d) :
    (rightAction P x z).app d ⟨v, (eComp SSet.{u} x y z).app d ⟨a, b⟩⟩ =
      (rightAction P x y).app d ⟨(rightAction P y z).app d ⟨v, b⟩, a⟩ := by
  rw [← action_rightAction, ← action_rightAction P y z, ← action_rightAction]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (P.action_comp x y z) d) ⟨a, b, v⟩

/-- The exterior product, with the actual simplicial product at every pair of labels. -/
@[expose] def exteriorProduct : SimplicialPresheaf (SimplicialCategoryProduct.obj B B') where
  obj x := F.value x.unop.1 ⊗ G.value x.unop.2
  map x y := MonoidalClosed.curry
    (lift ((fst _ _ ⊗ₘ fst _ _) ≫ MonoidalClosed.uncurry (F.map (op x.unop.1) (op y.unop.1)))
      ((snd _ _ ⊗ₘ snd _ _) ≫ MonoidalClosed.uncurry (G.map (op x.unop.2) (op y.unop.2))))
  map_id x := by
    apply MonoidalClosed.uncurry_injective
    simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.enrichedCategorySelf_id, MonoidalClosed.id_eq]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨v, w⟩, ⟨⟩⟩
    apply Prod.ext
    · exact rightAction_identity F x.unop.1 d v
    · exact rightAction_identity G x.unop.2 d w
  map_comp x y z := by
    apply MonoidalClosed.uncurry_injective
    simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.enrichedCategorySelf_comp, MonoidalClosed.comp_eq]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨v, a, b⟩
    simp only [MonoidalClosed.compTranspose]
    change _ = ((ihom.ev (F.value y.unop.1 ⊗ G.value y.unop.2)).app
      (F.value z.unop.1 ⊗ G.value z.unop.2)).app d
      ⟨((ihom.ev (F.value x.unop.1 ⊗ G.value x.unop.2)).app
        (F.value y.unop.1 ⊗ G.value y.unop.2)).app d
        ⟨v, (MonoidalClosed.curry (productEvaluation F G y.unop x.unop)).app d a⟩,
        (MonoidalClosed.curry (productEvaluation F G z.unop y.unop)).app d b⟩
    rw [eval_curry, eval_curry]
    apply Prod.ext
    · exact rightAction_composition F z.unop.1 y.unop.1 x.unop.1 d b.1 a.1 v.1
    · exact rightAction_composition G z.unop.2 y.unop.2 x.unop.2 d b.2 a.2 v.2

theorem exteriorProduct_action (x y : SimplicialCategoryProduct.obj B B') :
    (exteriorProduct F G).action x y =
      lift ((fst _ _ ⊗ₘ fst _ _) ≫ F.action x.1 y.1)
        ((snd _ _ ⊗ₘ snd _ _) ≫ G.action x.2 y.2) := by
  unfold action
  change (β_ _ _).hom ≫ MonoidalClosed.uncurry
    (MonoidalClosed.curry (productEvaluation F G x y)) = _
  rw [MonoidalClosed.uncurry_curry]
  rfl

namespace Correspondence

/-- The product collage maps to the product of the two collages by matching the
old labels coordinatewise and sending its apex to the pair of apexes. -/
def exteriorProductComparison :
    asSCat (exteriorProduct F G) ⟶ SimplicialCategoryProduct.obj (asSCat F) (asSCat G) where
  obj
    | some x => (some x.1, some x.2)
    | none => (none, none)
  map x y := match x, y with
    | some _, some _ => 𝟙 _
    | some _, none => 𝟙 _
    | none, some _ => lift (𝟙 _) (𝟙 _)
    | none, none => lift (𝟙 _) (𝟙 _)
  map_id x := by
    cases x with
    | none =>
      change (𝟙 (𝟙_ SSet.{u})) ≫ lift (𝟙 _) (𝟙 _) =
        SimplicialCategoryProduct.productId (asSCat F) (asSCat G) (none, none)
      rw [Category.id_comp]
      rfl
    | some x => exact Category.comp_id _
  map_comp := by
    intro x y z
    cases x <;> cases y <;> cases z
    case some.some.none x y =>
      change (exteriorProduct F G).action x y ≫ 𝟙 _ = _
      rw [Category.comp_id, exteriorProduct_action]
      rfl
    all_goals
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨a,b⟩
      first
      | rfl
      | exact b.property.elim

theorem exteriorProductComparison_obj_injective :
    Function.Injective (exteriorProductComparison F G).obj := by
  intro x y h
  cases x <;> cases y
  case none.none => rfl
  case none.some y =>
    have h₁ : (none : Option B) = some y.1 := congrArg Prod.fst h
    cases h₁
  case some.none x =>
    have h₁ : some x.1 = (none : Option B) := congrArg Prod.fst h
    cases h₁
  case some.some x y =>
    exact congrArg some (Prod.ext
      (Option.some.inj (congrArg Prod.fst h)) (Option.some.inj (congrArg Prod.snd h)))

private def reversePairInitial (x : B) (y : B') :
    IsInitial ((hom F (apex F) (old F x)) ⊗ (hom G (apex G) (old G y))) := by
  let E := ((⊥ : (𝟙_ SSet.{u}).Subcomplex) : SSet.{u})
  change IsInitial (E ⊗ E)
  exact IsInitial.isInitialObj ((MonoidalCategory.tensorLeft E) : SSet.{u} ⥤ SSet.{u}) _
    Subcomplex.isInitialBot

theorem exteriorProductComparison_map_isIso (x y : asSCat (exteriorProduct F G)) :
    IsIso ((exteriorProductComparison F G).map x y) := by
  cases x <;> cases y
  case none.some y =>
    let h := reverseHomIsInitial (exteriorProduct F G) y
    let iso := h.uniqueUpToIso (reversePairInitial F G y.1 y.2)
    have w : (exteriorProductComparison F G).map none (some y) = iso.hom := h.hom_ext _ _
    exact w.symm ▸ iso.isIso_hom
  case none.none =>
    let U := 𝟙_ SSet.{u}
    change IsIso (lift (𝟙 U) (𝟙 U))
    refine ⟨fst _ _, lift_fst _ _, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simpa using (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u})).hom_ext
        (fst U U) (snd U U)
  all_goals change IsIso (𝟙 _); infer_instance

private theorem inclusion_exteriorProductComparison_π₁ :
    inclusion (exteriorProduct F G) ≫ exteriorProductComparison F G ≫
      SimplicialCategoryProduct.π₁ (asSCat F) (asSCat G) =
        SimplicialCategoryProduct.π₁ B B' ≫ inclusion F := by
  apply EnrichedFunctor.ext _ (fun _ ↦ rfl)
  intro x y
  change (𝟙 _ ≫ (𝟙 _ ≫ fst _ _)) ≫ 𝟙 _ = (fst _ _ ≫ 𝟙 _) ≫ 𝟙 _
  simp

private theorem inclusion_exteriorProductComparison_π₂ :
    inclusion (exteriorProduct F G) ≫ exteriorProductComparison F G ≫
      SimplicialCategoryProduct.π₂ (asSCat F) (asSCat G) =
        SimplicialCategoryProduct.π₂ B B' ≫ inclusion G := by
  apply EnrichedFunctor.ext _ (fun _ ↦ rfl)
  intro x y
  change (𝟙 _ ≫ (𝟙 _ ≫ snd _ _)) ≫ 𝟙 _ = (snd _ _ ≫ 𝟙 _) ≫ 𝟙 _
  simp

private theorem exteriorProductComparison_cancel {E : SmallSimplicialCategory.{u}}
    {g h : E ⟶ asSCat (exteriorProduct F G)}
    (e : g ≫ exteriorProductComparison F G = h ≫ exteriorProductComparison F G) : g = h := by
  obtain ⟨k, _, hk⟩ :=
    LeanFormalizations.Quasicategories.existsUnique_enrichedFactor
      (exteriorProductComparison F G) (exteriorProductComparison_obj_injective F G)
      (exteriorProductComparison_map_isIso F G) (h ≫ exteriorProductComparison F G)
      (fun x ↦ ⟨h.obj x, rfl⟩)
  exact (hk g e).trans (hk h rfl).symm

end Correspondence

open Correspondence

variable {S X : SSet.{u}}

private theorem relativeCone_obj_cases {C : SmallSimplicialCategory.{u}}
    (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ C) (z : coherentRelativeCone p φ) :
    (∃ x, z = (coherentRelativeConeBase p φ).obj x) ∨ z = coherentRelativeConeApex p φ := by
  have h := congrArg (fun k : coherentRelativeCone p φ ⟶ coherentRelativeCone p φ ↦ k.obj z)
    (coherentStraighteningSection_evaluation p φ)
  change (coherentStraighteningEvaluation p φ).obj ((coherentStraighteningSection p φ).obj z) = z at h
  cases hz : (coherentStraighteningSection p φ).obj z with
  | none =>
    rw [hz] at h
    exact Or.inr h.symm
  | some x =>
    rw [hz] at h
    exact Or.inl ⟨x, h.symm⟩

private abbrev productMarkedMaps (p : X ⟶ S)
    (φ : coherentRealization.obj S ⟶ SimplicialCategoryProduct.obj B B')
    (C : SmallSimplicialCategory.{u}) (i : SimplicialCategoryProduct.obj B B' ⟶ C) (v : C) :=
  { g : coherentRelativeCone p φ ⟶ C //
    coherentRelativeConeBase p φ ≫ g = i ∧ g.obj (coherentRelativeConeApex p φ) = v }

private def markedExteriorProductEquiv (p : X ⟶ S)
    (φ : coherentRealization.obj S ⟶ SimplicialCategoryProduct.obj B B') :
    coherentStraighteningMarkedMaps p φ (exteriorProduct F G) ≃
      productMarkedMaps p φ (asSCat F) (SimplicialCategoryProduct.π₁ B B' ≫ inclusion F) (apex F) ×
      productMarkedMaps p φ (asSCat G) (SimplicialCategoryProduct.π₂ B B' ≫ inclusion G) (apex G) := by
  let cmp := exteriorProductComparison F G
  let π₁ := SimplicialCategoryProduct.π₁ (asSCat F) (asSCat G)
  let π₂ := SimplicialCategoryProduct.π₂ (asSCat F) (asSCat G)
  let base := coherentRelativeConeBase p φ
  let v := coherentRelativeConeApex p φ
  let toProduct (g : coherentStraighteningMarkedMaps p φ (exteriorProduct F G)) :
      productMarkedMaps p φ (asSCat F) (SimplicialCategoryProduct.π₁ B B' ≫ inclusion F) (apex F) ×
      productMarkedMaps p φ (asSCat G) (SimplicialCategoryProduct.π₂ B B' ≫ inclusion G) (apex G) :=
    (⟨g.val ≫ cmp ≫ π₁, by
        rw [← Category.assoc, g.property.1]
        exact inclusion_exteriorProductComparison_π₁ F G,
      congrArg (fun z ↦ (cmp ≫ π₁).obj z) g.property.2⟩,
     ⟨g.val ≫ cmp ≫ π₂, by
        rw [← Category.assoc, g.property.1]
        exact inclusion_exteriorProductComparison_π₂ F G,
      congrArg (fun z ↦ (cmp ≫ π₂).obj z) g.property.2⟩)
  refine Equiv.ofBijective toProduct ⟨?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    apply exteriorProductComparison_cancel F G
    apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit _ _)
    · simpa only [BinaryFan.mk_fst, Category.assoc] using congrArg (fun f ↦ f.1.val) h
    · simpa only [BinaryFan.mk_snd, Category.assoc] using congrArg (fun f ↦ f.2.val) h
  · rintro ⟨a, b⟩
    let pair := SimplicialCategoryProduct.pair a.val b.val
    have lands (z : coherentRelativeCone p φ) : ∃ x, cmp.obj x = pair.obj z := by
      rcases relativeCone_obj_cases p φ z with ⟨x, rfl⟩ | rfl
      · refine ⟨some x, Prod.ext ?_ ?_⟩
        · exact (congrArg (fun f : SimplicialCategoryProduct.obj B B' ⟶ asSCat F ↦ f.obj x)
            a.property.1).symm
        · exact (congrArg (fun f : SimplicialCategoryProduct.obj B B' ⟶ asSCat G ↦ f.obj x)
            b.property.1).symm
      · exact ⟨none, Prod.ext a.property.2.symm b.property.2.symm⟩
    obtain ⟨g, h, _⟩ := LeanFormalizations.Quasicategories.existsUnique_enrichedFactor cmp
      (exteriorProductComparison_obj_injective F G) (exteriorProductComparison_map_isIso F G) pair lands
    change g ≫ cmp = pair at h
    have h₁ : g ≫ cmp ≫ π₁ = a.val := by
      rw [← Category.assoc, h]
      exact SimplicialCategoryProduct.pair_π₁ _ _
    have h₂ : g ≫ cmp ≫ π₂ = b.val := by
      rw [← Category.assoc, h]
      exact SimplicialCategoryProduct.pair_π₂ _ _
    have hgBase : base ≫ g = inclusion (exteriorProduct F G) := by
      apply exteriorProductComparison_cancel F G
      apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit _ _)
      · change (base ≫ g) ≫ cmp ≫ π₁ = inclusion (exteriorProduct F G) ≫ cmp ≫ π₁
        rw [Category.assoc, h₁, inclusion_exteriorProductComparison_π₁]
        exact a.property.1
      · change (base ≫ g) ≫ cmp ≫ π₂ = inclusion (exteriorProduct F G) ≫ cmp ≫ π₂
        rw [Category.assoc, h₂, inclusion_exteriorProductComparison_π₂]
        exact b.property.1
    have hgApex : g.obj v = apex (exteriorProduct F G) := by
      apply exteriorProductComparison_obj_injective F G
      exact (congrArg (fun f : coherentRelativeCone p φ ⟶ _ ↦ f.obj v) h).trans
        (Prod.ext a.property.2 b.property.2)
    exact ⟨⟨g, hgBase, hgApex⟩, Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)⟩

end SimplicialPresheaf

open SimplicialPresheaf SimplicialPresheaf.Correspondence

variable {B B' D : SmallSimplicialCategory.{u}} {S T X : SSet.{u}}

private def probeMkEquiv (P R : Over S) : (P ⟶ R) ≃ (Over.mk P.hom ⟶ R) where
  toFun m := Over.homMk m.left (Over.w m)
  invFun m := Over.homMk m.left (Over.w m)
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv _ := Over.OverMorphism.ext rfl

private theorem probeMkEquiv_comp {P Q R : Over S} (f : P ⟶ Q) (g : Q ⟶ R) :
    probeMkEquiv P R (f ≫ g) =
      (Over.homMk f.left (Over.w f) : Over.mk P.hom ⟶ Over.mk Q.hom) ≫ probeMkEquiv Q R g :=
  Over.OverMorphism.ext rfl

set_option backward.isDefEq.respectTransparency false in
private def probeBaseChangeEquiv (k : S ⟶ T) (φ : coherentRealization.obj T ⟶ D)
    (a : D) (P : Over S) :
    (P ⟶ coherentUnstraightening (coherentRealization.map k ≫ φ) a) ≃
      ((Over.map k).obj P ⟶ coherentUnstraightening φ a) := by
  let p := P.hom
  let π := simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)
  let f := (coherentRealizationAdjunction.homEquiv S D) (coherentRealization.map k ≫ φ)
  let g := (coherentRealizationAdjunction.homEquiv T D) φ
  have h : f = k ≫ g := coherentRealizationAdjunction.homEquiv_naturality_left k φ
  refine {
    toFun := fun m ↦ Over.homMk (pullback.lift (m.left ≫ pullback.fst π f) (p ≫ k) ?_)
      (pullback.lift_snd _ _ _)
    invFun := fun m ↦ Over.homMk (pullback.lift (m.left ≫ pullback.fst π g) p ?_)
      (pullback.lift_snd _ _ _)
    left_inv := ?_
    right_inv := ?_ }
  · change (m.left ≫ pullback.fst π f) ≫ π = (p ≫ k) ≫ g
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    have hm : m.left ≫ pullback.snd π f = p := Over.w m
    rw [hm, h, Category.assoc]
  · change (m.left ≫ pullback.fst π g) ≫ π = p ≫ f
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    have hm : m.left ≫ pullback.snd π g = p ≫ k := Over.w m
    rw [hm, h, Category.assoc]
  · intro m
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change pullback.lift (pullback.lift (m.left ≫ pullback.fst π f) (p ≫ k) _ ≫
        pullback.fst π g) p _ ≫ pullback.fst π f = m.left ≫ pullback.fst π f
      rw [pullback.lift_fst, pullback.lift_fst]
    · change pullback.lift _ p _ ≫ pullback.snd π f = m.left ≫ pullback.snd π f
      rw [pullback.lift_snd]
      exact (Over.w m).symm
  · intro m
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change pullback.lift (pullback.lift (m.left ≫ pullback.fst π g) p _ ≫
        pullback.fst π f) (p ≫ k) _ ≫ pullback.fst π g = m.left ≫ pullback.fst π g
      rw [pullback.lift_fst, pullback.lift_fst]
    · change pullback.lift _ (p ≫ k) _ ≫ pullback.snd π g = m.left ≫ pullback.snd π g
      rw [pullback.lift_snd]
      exact (Over.w m).symm

private theorem probeBaseChangeEquiv_fst (k : S ⟶ T) (φ : coherentRealization.obj T ⟶ D)
    (a : D) (P : Over S) (m : P ⟶ coherentUnstraightening (coherentRealization.map k ≫ φ) a) :
    (probeBaseChangeEquiv k φ a P m).left ≫ pullback.fst _ _ = m.left ≫ pullback.fst _ _ := by
  unfold probeBaseChangeEquiv
  exact pullback.lift_fst _ _ _

private theorem probeBaseChangeEquiv_comp (k : S ⟶ T) (φ : coherentRealization.obj T ⟶ D)
    (a : D) {P Q : Over S} (f : P ⟶ Q)
    (g : Q ⟶ coherentUnstraightening (coherentRealization.map k ≫ φ) a) :
    probeBaseChangeEquiv k φ a P (f ≫ g) =
      (Over.map k).map f ≫ probeBaseChangeEquiv k φ a Q g := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (probeBaseChangeEquiv k φ a P (f ≫ g)).left ≫ pullback.fst _ _ =
      (f.left ≫ (probeBaseChangeEquiv k φ a Q g).left) ≫ pullback.fst _ _
    rw [probeBaseChangeEquiv_fst]
    exact (Category.assoc _ _ _).trans (congrArg (f.left ≫ ·) (probeBaseChangeEquiv_fst k φ a Q g).symm) |>.trans
      (Category.assoc _ _ _).symm
  · exact (Over.w (probeBaseChangeEquiv k φ a P (f ≫ g))).trans
      (Over.w ((Over.map k).map f ≫ probeBaseChangeEquiv k φ a Q g)).symm

/-- The exterior product of two simplicial sets over possibly different bases. -/
abbrev overExteriorProduct (A : Over S) (B : Over T) : Over (S ⊗ T) :=
  Over.mk (A.hom ⊗ₘ B.hom)

private def overExteriorProductHomEquiv (A : Over S) (B : Over T) (P : Over (S ⊗ T)) :
    (P ⟶ overExteriorProduct A B) ≃
      (((Over.map (fst S T)).obj P ⟶ A) × ((Over.map (snd S T)).obj P ⟶ B)) where
  toFun m := (Over.homMk (m.left ≫ fst A.left B.left) (by
      change (m.left ≫ fst _ _) ≫ A.hom = P.hom ≫ fst _ _
      have hm : m.left ≫ (A.hom ⊗ₘ B.hom) = P.hom := Over.w m
      rw [Category.assoc, ← CartesianMonoidalCategory.tensorHom_fst A.hom B.hom,
        ← Category.assoc, hm]),
    Over.homMk (m.left ≫ snd A.left B.left) (by
      change (m.left ≫ snd _ _) ≫ B.hom = P.hom ≫ snd _ _
      have hm : m.left ≫ (A.hom ⊗ₘ B.hom) = P.hom := Over.w m
      rw [Category.assoc, ← CartesianMonoidalCategory.tensorHom_snd A.hom B.hom,
        ← Category.assoc, hm]))
  invFun m := Over.homMk (lift m.1.left m.2.left) (by
    apply CartesianMonoidalCategory.hom_ext
    · change (lift m.1.left m.2.left ≫ (A.hom ⊗ₘ B.hom)) ≫ fst _ _ = P.hom ≫ fst _ _
      simpa only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.lift_fst_assoc, Over.map_obj_hom]
        using Over.w m.1
    · change (lift m.1.left m.2.left ≫ (A.hom ⊗ₘ B.hom)) ≫ snd _ _ = P.hom ≫ snd _ _
      simpa only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_snd_assoc, Over.map_obj_hom]
        using Over.w m.2)
  left_inv m := by
    apply Over.OverMorphism.ext
    change lift (m.left ≫ fst _ _) (m.left ≫ snd _ _) = m.left
    apply CartesianMonoidalCategory.hom_ext
    · exact lift_fst _ _
    · exact lift_snd _ _
  right_inv m := by
    apply Prod.ext
    · apply Over.OverMorphism.ext
      exact lift_fst _ _
    · apply Over.OverMorphism.ext
      exact lift_snd _ _

private theorem overExteriorProductHomEquiv_comp (A : Over S) (B : Over T)
    {P Q : Over (S ⊗ T)} (f : P ⟶ Q) (g : Q ⟶ overExteriorProduct A B) :
    overExteriorProductHomEquiv A B P (f ≫ g) =
      ((Over.map (fst S T)).map f ≫ (overExteriorProductHomEquiv A B Q g).1,
        (Over.map (snd S T)).map f ≫ (overExteriorProductHomEquiv A B Q g).2) := by
  apply Prod.ext <;> apply Over.OverMorphism.ext <;> exact Category.assoc _ _ _

/-- The old-base label of the exterior product is induced by the two simplicial projections. -/
def exteriorProductLabel (φ : coherentRealization.obj S ⟶ B)
    (ψ : coherentRealization.obj T ⟶ B') :
    coherentRealization.obj (S ⊗ T) ⟶ SimplicialCategoryProduct.obj B B' :=
  SimplicialCategoryProduct.pair
    (coherentRealization.map (fst S T) ≫ φ) (coherentRealization.map (snd S T) ≫ ψ)

private def coordinateProbeEquiv {C : SmallSimplicialCategory.{u}}
    (P : Over S) (label : coherentRealization.obj S ⟶ C) (i : C ⟶ D) (a : D)
    (k : S ⟶ T) (φ : coherentRealization.obj T ⟶ D) (h : label ≫ i = coherentRealization.map k ≫ φ) :
    {g : coherentRelativeCone P.hom label ⟶ D //
      coherentRelativeConeBase P.hom label ≫ g = i ∧ g.obj (coherentRelativeConeApex P.hom label) = a} ≃
      ((Over.map k).obj P ⟶ coherentUnstraightening φ a) :=
  (coherentUnstraighteningHomEquiv P.hom label i a).symm.trans
    ((probeMkEquiv P _).symm.trans
      (((Iso.refl P).homCongr (eqToIso (congrArg (fun l ↦ coherentUnstraightening l a) h))).trans
        (probeBaseChangeEquiv k φ a P)))

private theorem coordinateProbeEquiv_comp {C : SmallSimplicialCategory.{u}}
    {P Q : Over S} (f : P ⟶ Q) (label : coherentRealization.obj S ⟶ C) (i : C ⟶ D) (a : D)
    (k : S ⟶ T) (φ : coherentRealization.obj T ⟶ D) (h : label ≫ i = coherentRealization.map k ≫ φ)
    (gP : {g : coherentRelativeCone P.hom label ⟶ D //
      coherentRelativeConeBase P.hom label ≫ g = i ∧ g.obj (coherentRelativeConeApex P.hom label) = a})
    (gQ : {g : coherentRelativeCone Q.hom label ⟶ D //
      coherentRelativeConeBase Q.hom label ≫ g = i ∧ g.obj (coherentRelativeConeApex Q.hom label) = a})
    (hg : gP.val = coherentRelativeConeMap f.left (Over.w f) label ≫ gQ.val) :
    coordinateProbeEquiv P label i a k φ h gP =
      (Over.map k).map f ≫ coordinateProbeEquiv Q label i a k φ h gQ := by
  let eP := (probeMkEquiv P _).trans (coherentUnstraighteningHomEquiv P.hom label i a)
  let eQ := (probeMkEquiv Q _).trans (coherentUnstraighteningHomEquiv Q.hom label i a)
  have eq : eP.symm gP = f ≫ eQ.symm gQ := by
    apply eP.injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    change gP.val = (coherentUnstraighteningHomEquiv P.hom label i a
      (probeMkEquiv P _ (f ≫ eQ.symm gQ))).val
    rw [probeMkEquiv_comp, coherentUnstraighteningHomEquiv_naturality]
    exact hg.trans (congrArg (fun g ↦ coherentRelativeConeMap f.left (Over.w f) label ≫ g.val)
      (eQ.apply_symm_apply gQ).symm)
  change probeBaseChangeEquiv k φ a P
    ((Iso.refl P).homCongr _ (eP.symm gP)) =
    (Over.map k).map f ≫ probeBaseChangeEquiv k φ a Q ((Iso.refl Q).homCongr _ (eQ.symm gQ))
  rw [eq]
  simp only [Iso.homCongr_apply, Iso.refl_inv, Category.id_comp]
  rw [Category.assoc, probeBaseChangeEquiv_comp]

variable (F : SimplicialPresheaf B) (G : SimplicialPresheaf B')
variable (φ : coherentRealization.obj S ⟶ B) (ψ : coherentRealization.obj T ⟶ B')


private abbrev unstraighteningSliceLeg (l : coherentRealization.obj S ⟶ D) (a : D) :
    (coherentUnstraightening l a).left ⟶
      simplicialOvercategory (coherentUnstraighteningNervePoint a) :=
  pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
    ((coherentRealizationAdjunction.homEquiv S D) l)

private theorem unstraighteningTransport_fst {l l' : coherentRealization.obj S ⟶ D}
    (h : l = l') (a : D) (P : Over S) (m : P ⟶ coherentUnstraightening l a) :
    ((Iso.refl P).homCongr (eqToIso (congrArg (fun j ↦ coherentUnstraightening j a) h)) m).left ≫
      unstraighteningSliceLeg l' a = m.left ≫ unstraighteningSliceLeg l a := by
  subst l'
  simp

private theorem coordinateProbeEquiv_coneLeg {C : SmallSimplicialCategory.{u}}
    (P : Over S) (label : coherentRealization.obj S ⟶ C) (i : C ⟶ D) (a : D)
    (k : S ⟶ T) (φ : coherentRealization.obj T ⟶ D) (h : label ≫ i = coherentRealization.map k ≫ φ)
    (g : {g : coherentRelativeCone P.hom label ⟶ D //
      coherentRelativeConeBase P.hom label ≫ g = i ∧ g.obj (coherentRelativeConeApex P.hom label) = a}) :
    pushout.inl (coherentRealization.map (simplicialJoinInl P.left (Δ[0] : SSet.{u})))
      (coherentRealization.map P.hom ≫ label) ≫ g.val =
      (coherentRealizationAdjunction.homEquiv _ D).symm
        ((simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) P.left)
          ((coordinateProbeEquiv P label i a k φ h g).left ≫ unstraighteningSliceLeg φ a)).val := by
  let eq := coherentUnstraighteningHomEquiv P.hom label i a
  have hg := coherentUnstraighteningHomEquiv_coneLeg P.hom label i a (eq.symm g)
  change _ ≫ (eq (eq.symm g)).val = _ at hg
  rw [Equiv.apply_symm_apply] at hg
  refine hg.trans (congrArg (fun m : P.left ⟶ simplicialOvercategory (coherentUnstraighteningNervePoint a) ↦
    (coherentRealizationAdjunction.homEquiv _ D).symm
      ((simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) P.left) m).val) ?_)
  change (eq.symm g).left ≫ unstraighteningSliceLeg (label ≫ i) a =
    (probeBaseChangeEquiv k φ a P (((Iso.refl P).homCongr
      (eqToIso (congrArg (fun l ↦ coherentUnstraightening l a) h))) ((probeMkEquiv P _).symm (eq.symm g)))).left
      ≫ unstraighteningSliceLeg φ a
  let n := (probeMkEquiv P _).symm (eq.symm g)
  exact ((probeBaseChangeEquiv_fst k φ a P
    (((Iso.refl P).homCongr (eqToIso (congrArg (fun l ↦ coherentUnstraightening l a) h))) n)).trans
      (unstraighteningTransport_fst h a P n)).symm

private theorem exteriorProductLabel_comp₁ :
    exteriorProductLabel φ ψ ≫ SimplicialCategoryProduct.π₁ B B' ≫ inclusion F =
      coherentRealization.map (fst S T) ≫ (φ ≫ inclusion F) := by
  simp [exteriorProductLabel, SimplicialCategoryProduct.pair_π₁_assoc]

private theorem exteriorProductLabel_comp₂ :
    exteriorProductLabel φ ψ ≫ SimplicialCategoryProduct.π₂ B B' ≫ inclusion G =
      coherentRealization.map (snd S T) ≫ (ψ ≫ inclusion G) := by
  simp [exteriorProductLabel, SimplicialCategoryProduct.pair_π₂_assoc]

private def exteriorProductProbeEquiv (P : Over (S ⊗ T)) :
    (P ⟶ (exteriorProduct F G).unstraightening (exteriorProductLabel φ ψ)) ≃
      (((Over.map (fst S T)).obj P ⟶ F.unstraightening φ) ×
        ((Over.map (snd S T)).obj P ⟶ G.unstraightening ψ)) :=
  (probeMkEquiv P _).trans
    ((coherentUnstraighteningHomEquiv P.hom (exteriorProductLabel φ ψ)
      (inclusion (exteriorProduct F G)) (apex (exteriorProduct F G))).trans
      ((markedExteriorProductEquiv F G P.hom (exteriorProductLabel φ ψ)).trans
        (Equiv.prodCongr
          (coordinateProbeEquiv P (exteriorProductLabel φ ψ)
            (SimplicialCategoryProduct.π₁ B B' ≫ inclusion F) (apex F) (fst S T)
            (φ ≫ inclusion F) (exteriorProductLabel_comp₁ F φ ψ))
          (coordinateProbeEquiv P (exteriorProductLabel φ ψ)
            (SimplicialCategoryProduct.π₂ B B' ≫ inclusion G) (apex G) (snd S T)
            (ψ ≫ inclusion G) (exteriorProductLabel_comp₂ G φ ψ)))))

private theorem exteriorProductProbeEquiv_comp {P Q : Over (S ⊗ T)}
    (f : P ⟶ Q) (g : Q ⟶ (exteriorProduct F G).unstraightening (exteriorProductLabel φ ψ)) :
    exteriorProductProbeEquiv F G φ ψ P (f ≫ g) =
      ((Over.map (fst S T)).map f ≫ (exteriorProductProbeEquiv F G φ ψ Q g).1,
       (Over.map (snd S T)).map f ≫ (exteriorProductProbeEquiv F G φ ψ Q g).2) := by
  let label := exteriorProductLabel φ ψ
  have hn := coherentUnstraighteningHomEquiv_naturality f.left (Over.w f) label
      (inclusion (exteriorProduct F G)) (apex (exteriorProduct F G)) (probeMkEquiv Q _ g)
  have h := (congrArg (fun m ↦ (coherentUnstraighteningHomEquiv P.hom label
      (inclusion (exteriorProduct F G)) (apex (exteriorProduct F G)) m).val) (probeMkEquiv_comp f g)).trans hn
  apply Prod.ext
  · apply coordinateProbeEquiv_comp
    exact (congrArg (fun k ↦ k ≫ exteriorProductComparison F G ≫
      SimplicialCategoryProduct.π₁ (asSCat F) (asSCat G)) h).trans (Category.assoc _ _ _)
  · apply coordinateProbeEquiv_comp
    exact (congrArg (fun k ↦ k ≫ exteriorProductComparison F G ≫
      SimplicialCategoryProduct.π₂ (asSCat F) (asSCat G)) h).trans (Category.assoc _ _ _)

private def exteriorProductOverProbeEquiv (P : Over (S ⊗ T)) :
    (P ⟶ (exteriorProduct F G).unstraightening (exteriorProductLabel φ ψ)) ≃
      (P ⟶ overExteriorProduct (F.unstraightening φ) (G.unstraightening ψ)) :=
  (exteriorProductProbeEquiv F G φ ψ P).trans (overExteriorProductHomEquiv _ _ P).symm

private theorem exteriorProductOverProbeEquiv_comp {P Q : Over (S ⊗ T)}
    (f : P ⟶ Q) (g : Q ⟶ (exteriorProduct F G).unstraightening (exteriorProductLabel φ ψ)) :
    exteriorProductOverProbeEquiv F G φ ψ P (f ≫ g) =
      f ≫ exteriorProductOverProbeEquiv F G φ ψ Q g := by
  apply (overExteriorProductHomEquiv (F.unstraightening φ) (G.unstraightening ψ) P).injective
  rw [overExteriorProductHomEquiv_comp]
  simpa [exteriorProductOverProbeEquiv] using exteriorProductProbeEquiv_comp F G φ ψ f g

/-- Coherent unstraightening takes the exterior product to the exterior product over
the original product of simplicial bases. -/
def coherentUnstraighteningExteriorProductIso :
    (exteriorProduct F G).unstraightening (exteriorProductLabel φ ψ) ≅
      overExteriorProduct (F.unstraightening φ) (G.unstraightening ψ) := by
  let A := (exteriorProduct F G).unstraightening (exteriorProductLabel φ ψ)
  let e := exteriorProductOverProbeEquiv F G φ ψ
  have he : IsIso (e A (𝟙 A)) := by
    apply isIso_of_yoneda_map_bijective
    intro P
    convert (e P).bijective using 1
    funext m
    simpa only [Category.comp_id] using (exteriorProductOverProbeEquiv_comp F G φ ψ m (𝟙 A)).symm
  exact asIso (e A (𝟙 A))

local instance (priority := 2000) unstraighteningParameterValueEnrichment :
    EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

/-- A constant enriched presheaf at a simplicial set, with trivial action. -/
@[expose] def SimplicialPresheaf.const (C : SmallSimplicialCategory.{u}) (K : SSet.{u}) :
    SimplicialPresheaf C where
  obj _ := K
  map _ _ := MonoidalClosed.curry (fst _ _)
  map_id x := by
    apply MonoidalClosed.uncurry_injective
    simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.enrichedCategorySelf_id, MonoidalClosed.id_eq]
    rfl
  map_comp x y z := by
    apply MonoidalClosed.uncurry_injective
    simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.enrichedCategorySelf_comp, MonoidalClosed.comp_eq]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨v, a, b⟩
    change v = ((ihom.ev K).app K).app d
      ⟨((ihom.ev K).app K).app d ⟨v, (MonoidalClosed.curry (fst K _)).app d a⟩,
        (MonoidalClosed.curry (fst K _)).app d b⟩
    rw [SimplicialPresheaf.eval_curry, SimplicialPresheaf.eval_curry]
    rfl

theorem SimplicialPresheaf.const_action (C : SmallSimplicialCategory.{u}) (K : SSet.{u}) (x y : C) :
    (SimplicialPresheaf.const C K).action x y = snd _ _ := by
  unfold SimplicialPresheaf.action
  change (β_ (x ⟶[SSet.{u}] y) K).hom ≫
    MonoidalClosed.uncurry (MonoidalClosed.curry (fst K (x ⟶[SSet.{u}] y))) =
      snd (x ⟶[SSet.{u}] y) K
  rw [MonoidalClosed.uncurry_curry]
  rfl

open LeanFormalizations.Quasicategories (rightMappingSingular projectionMate)

/-- The old base of the constant parameter diagram. -/
abbrev pointParameterCategory : SmallSimplicialCategory.{u} := coherentRealization.obj (Δ[0] : SSet.{u})

/-- A simplicial parameter viewed as a constant diagram over the point. -/
abbrev pointParameterPresheaf (K : SSet.{u}) :=
  SimplicialPresheaf.const pointParameterCategory K

/-- The canonical map into the actual Q-singular complex, adjoint to the Q projection. -/
abbrev coherentSingularUnit : 𝟭 SSet.{u} ⟶ rightMappingSingular coherentRealizationObjectsIso :=
  projectionMate coherentRightMappingAdjunction coherentRightMappingProjection

/-- Unstraightening a constant diagram over the point has the actual Q-singular complex
as its total simplicial set. -/
def coherentUnstraighteningPointIso (K : SSet.{u}) :
    ((pointParameterPresheaf K).unstraightening (𝟙 pointParameterCategory)).left ≅
      (rightMappingSingular coherentRealizationObjectsIso).obj K := by
  let p := (pointParameterPresheaf K).unstraightening (𝟙 pointParameterCategory)
  let x := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 1)
  let s : (Δ[0] : SSet.{u}) ⟶ Δ[0] := SSet.const x
  have hs : IsIso s := isIso_of_isTerminal stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀ _
  exact (asIso (pullback.fst p.hom s)).symm ≪≫
    (pointParameterPresheaf K).unstraighteningFiberIso (𝟙 pointParameterCategory) x


/-- The point unit is the original strict-fiber comparison followed by the
canonical point-fiber identification. -/
theorem coherentUnstraighteningPointComparison_comp_iso (K : SSet.{u}) :
    let x := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 1)
    let P := (pointParameterPresheaf K).unstraightening (𝟙 pointParameterCategory)
    (pointParameterPresheaf K).unstraighteningFiberComparison (𝟙 pointParameterCategory) x ≫
      pullback.fst P.hom (SSet.const x) ≫ (coherentUnstraighteningPointIso K).hom =
        coherentSingularUnit.app K := by
  let x := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 1)
  let P := (pointParameterPresheaf K).unstraightening (𝟙 pointParameterCategory)
  let q := (pointParameterPresheaf K).unstraighteningFiberComparison (𝟙 pointParameterCategory) x
  let s : (Δ[0] : SSet.{u}) ⟶ Δ[0] := SSet.const x
  have hs : IsIso s := isIso_of_isTerminal stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀ _
  let e := asIso (pullback.fst P.hom s)
  let r := ((pointParameterPresheaf K).unstraighteningFiberIso (𝟙 pointParameterCategory) x).hom
  change q ≫ e.hom ≫ e.inv ≫ r = coherentSingularUnit.app K
  exact (congrArg (q ≫ ·) (e.hom_inv_id_assoc r)).trans
    ((pointParameterPresheaf K).unstraighteningFiberComparison_comp_iso
      (𝟙 pointParameterCategory) x)

/-- The specialization over the point is the product with the Q-singular
complex of the parameter. -/
def coherentUnstraighteningParameterIso (K : SSet.{u}) :
    ((exteriorProduct F (pointParameterPresheaf K)).unstraightening
      (exteriorProductLabel φ (𝟙 pointParameterCategory))).left ≅
      (F.unstraightening φ).left ⊗ (rightMappingSingular coherentRealizationObjectsIso).obj K :=
  (Over.forget _).mapIso (coherentUnstraighteningExteriorProductIso
    F (pointParameterPresheaf K) φ (𝟙 pointParameterCategory)) ≪≫
    whiskerLeftIso (F.unstraightening φ).left (coherentUnstraighteningPointIso K)

namespace SimplicialPresheaf

variable {B : SmallSimplicialCategory.{u}} {F G H : SimplicialPresheaf B}
variable {K L : SSet.{u}}

/-- A parameterized transformation intertwines the original simplicial actions
in every degree. -/
@[ext] structure ParameterizedTransformation (F G : SimplicialPresheaf B) (K : SSet.{u}) where
  app (x : B) : F.value x ⊗ K ⟶ G.value x
  naturality (x y : B) :
    (α_ (x ⟶[SSet.{u}] y) (F.value y) K).inv ≫ (F.action x y ▷ K) ≫ app x =
      ((x ⟶[SSet.{u}] y) ◁ app y) ≫ G.action x y

namespace ParameterizedTransformation

theorem naturality_app (a : ParameterizedTransformation F G K) (x y : B)
    (d : SimplexCategoryᵒᵖ) (h : (x ⟶[SSet.{u}] y).obj d)
    (v : (F.value y).obj d) (k : K.obj d) :
    (a.app x).app d ⟨(F.action x y).app d ⟨h, v⟩, k⟩ =
      (G.action x y).app d ⟨h, (a.app y).app d ⟨v, k⟩⟩ :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality x y) d) ⟨h, v, k⟩

@[expose] def reparameterize (f : K ⟶ L) (a : ParameterizedTransformation F G L) :
    ParameterizedTransformation F G K where
  app x := F.value x ◁ f ≫ a.app x
  naturality x y := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨h, v, k⟩
    exact a.naturality_app x y d h v (f.app d k)

@[expose] def id (F : SimplicialPresheaf B) (K : SSet.{u}) : ParameterizedTransformation F F K where
  app _ := fst _ _
  naturality _ _ := rfl

@[expose] def comp (a : ParameterizedTransformation F G K) (b : ParameterizedTransformation G H K) :
    ParameterizedTransformation F H K where
  app x := lift (a.app x) (snd _ _) ≫ b.app x
  naturality x y := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨h, v, k⟩
    exact congrArg (fun value ↦ (b.app x).app d ⟨value, k⟩) (a.naturality_app x y d h v k) |>.trans
      (b.naturality_app x y d h ((a.app y).app d ⟨v, k⟩) k)

/-- The original transformation on the exterior products, retaining the same
parameter in the second component. -/
def exterior (a : ParameterizedTransformation F G K) :
    SimplicialPresheafDiagram.mk (exteriorProduct F (pointParameterPresheaf K)) ⟶
      SimplicialPresheafDiagram.mk (exteriorProduct G (pointParameterPresheaf K)) :=
  Transformation.ofAction (fun x ↦ lift (a.app x.1) (snd _ _)) (fun x y ↦ by
    rw [exteriorProduct_action, exteriorProduct_action, const_action]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨h, h'⟩, ⟨v, k⟩⟩
    exact Prod.ext (a.naturality_app x.1 y.1 d h v k) rfl)

@[simp] theorem exterior_component (a : ParameterizedTransformation F G K)
    (x : SimplicialCategoryProduct.obj B pointParameterCategory) :
    SimplicialPresheafDiagram.component (a.exterior) x = lift (a.app x.1) (snd _ _) :=
  Transformation.mapValue_ofAction _ _ _

theorem exterior_id (F : SimplicialPresheaf B) (K : SSet.{u}) :
    (id F K).exterior = 𝟙 _ := by
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  simp only [id, exterior_component, CartesianMonoidalCategory.lift_fst_snd,
    SimplicialPresheafDiagram.component_id]
  rfl

theorem exterior_comp (a : ParameterizedTransformation F G K) (b : ParameterizedTransformation G H K) :
    (a.comp b).exterior = a.exterior ≫ b.exterior := by
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  simp only [exterior_component, SimplicialPresheafDiagram.component_comp, comp]
  rfl

end ParameterizedTransformation



/-- Transform the constant point diagram using the original parameter map. -/
def pointParameterChange (f : K ⟶ L) :
    SimplicialPresheafDiagram.mk (pointParameterPresheaf K) ⟶
      SimplicialPresheafDiagram.mk (pointParameterPresheaf L) :=
  Transformation.ofAction (fun _ ↦ f) (fun x y ↦ by
    rw [const_action, const_action]
    rfl)

@[simp] theorem pointParameterChange_component (f : K ⟶ L) (x : pointParameterCategory) :
    SimplicialPresheafDiagram.component (pointParameterChange f) x = f :=
  Transformation.mapValue_ofAction _ _ _

/-- Change the parameter while retaining the original presheaf value. -/
def parameterChange (F : SimplicialPresheaf B) (f : K ⟶ L) :
    SimplicialPresheafDiagram.mk (exteriorProduct F (pointParameterPresheaf K)) ⟶
      SimplicialPresheafDiagram.mk (exteriorProduct F (pointParameterPresheaf L)) :=
  Transformation.ofAction (fun x ↦ F.value x.1 ◁ f) (fun x y ↦ by
    rw [exteriorProduct_action, exteriorProduct_action, const_action, const_action]
    rfl)

@[simp] theorem parameterChange_component (F : SimplicialPresheaf B) (f : K ⟶ L)
    (x : SimplicialCategoryProduct.obj B pointParameterCategory) :
    SimplicialPresheafDiagram.component (parameterChange F f) x = F.value x.1 ◁ f :=
  Transformation.mapValue_ofAction _ _ _

theorem ParameterizedTransformation.exterior_reparameterize (f : K ⟶ L)
    (a : ParameterizedTransformation F G L) :
    (a.reparameterize f).exterior ≫ parameterChange G f = parameterChange F f ≫ a.exterior := by
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  simp only [SimplicialPresheafDiagram.component_comp, parameterChange_component,
    ParameterizedTransformation.exterior_component, ParameterizedTransformation.reparameterize]
  rfl

/-- The simplicial mapping object of enriched presheaves. Its simplices are
actual families of transformations parametrized by the standard simplex. -/
@[expose] def enrichedMapping (F G : SimplicialPresheaf B) : SSet.{u} where
  obj d := ParameterizedTransformation F G (stdSimplex.obj d.unop)
  map f := ↾(ParameterizedTransformation.reparameterize (stdSimplex.map f.unop))
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro a
    ext x
    simp [ParameterizedTransformation.reparameterize]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    ext x
    simp [ParameterizedTransformation.reparameterize, Category.assoc]

end SimplicialPresheaf

open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)

private def postcomposeMarked {C : SmallSimplicialCategory.{u}}
    (p : X ⟶ S) (label : coherentRealization.obj S ⟶ C) {P Q : SimplicialPresheaf C}
    (g : coherentStraighteningMarkedMaps p label P)
    (a : SimplicialPresheafDiagram.mk P ⟶ SimplicialPresheafDiagram.mk Q) :
    coherentStraighteningMarkedMaps p label Q :=
  ⟨g.val ≫ Correspondence.map a, by
      rw [← Category.assoc, g.property.1, inclusion_map],
    congrArg (Correspondence.map a).obj g.property.2⟩

/-- The relative-cone classification of an unstraightening map postcomposes with
the actual map of presheaf correspondences. -/
theorem classifyUnstraighteningMap {C : SmallSimplicialCategory.{u}} (p : X ⟶ S)
    (label : coherentRealization.obj S ⟶ C) {P Q : SimplicialPresheaf C}
    (m : Over.mk p ⟶ P.unstraightening label)
    (a : SimplicialPresheafDiagram.mk P ⟶ SimplicialPresheafDiagram.mk Q) :
    (coherentUnstraighteningHomEquiv p label (inclusion Q) (apex Q)
      (m ≫ coherentUnstraighteningMap label a)).val =
    (coherentUnstraighteningHomEquiv p label (inclusion P) (apex P) m).val ≫ Correspondence.map a := by
  let g := coherentUnstraighteningHomEquiv p label (inclusion P) (apex P) m
  let h := coherentUnstraighteningHomEquiv p label (inclusion Q) (apex Q)
    (m ≫ coherentUnstraighteningMap label a)
  let g' := postcomposeMarked p label g a
  suffices h = g' from congrArg Subtype.val this
  apply (coherentStraighteningMarkedEquiv p label Q).injective
  apply Transformation.ext_mapValue
  intro x
  have he := coherentStraighteningHomEquiv_naturality_diagram label (Over.mk p) m a
  have hc := congrArg (fun k ↦ SimplicialPresheafDiagram.component k x) he
  rw [SimplicialPresheafDiagram.component_comp,
    coherentStraighteningHomEquiv_mk_component, coherentStraighteningHomEquiv_mk_component] at hc
  unfold coherentStraighteningMarkedEquiv
  change Transformation.mapValue (coherentStraighteningMarkedToTransformation p label Q h) x =
    Transformation.mapValue (coherentStraighteningMarkedToTransformation p label Q g') x
  rw [markedToTransformation_value, markedToTransformation_value]
  refine hc.trans (homMap_comp (F := g.val) (G := Correspondence.map a) (H := g'.val) rfl
    _ _ (c := old P x) (d := apex P) rfl rfl _ _)


private theorem coordinateProbeEquiv_map_diagram {C E : SmallSimplicialCategory.{u}}
    (P : Over S) (label : coherentRealization.obj S ⟶ C) (k : S ⟶ T)
    (base : coherentRealization.obj T ⟶ E) {A A' : SimplicialPresheaf E}
    (i : C ⟶ asSCat A) (i' : C ⟶ asSCat A')
    (h : label ≫ i = coherentRealization.map k ≫ (base ≫ inclusion A))
    (h' : label ≫ i' = coherentRealization.map k ≫ (base ≫ inclusion A'))
    (g : {g : coherentRelativeCone P.hom label ⟶ asSCat A //
      coherentRelativeConeBase P.hom label ≫ g = i ∧
      g.obj (coherentRelativeConeApex P.hom label) = apex A})
    (g' : {g : coherentRelativeCone P.hom label ⟶ asSCat A' //
      coherentRelativeConeBase P.hom label ≫ g = i' ∧
      g.obj (coherentRelativeConeApex P.hom label) = apex A'})
    (a : SimplicialPresheafDiagram.mk A ⟶ SimplicialPresheafDiagram.mk A')
    (hg : g'.val = g.val ≫ Correspondence.map a) :
      coordinateProbeEquiv P label i' (apex A') k (base ≫ inclusion A') h' g' =
        coordinateProbeEquiv P label i (apex A) k (base ≫ inclusion A) h g ≫
          coherentUnstraighteningMap base a := by
  let m := coordinateProbeEquiv P label i (apex A) k (base ≫ inclusion A) h g
  let m' := coordinateProbeEquiv P label i' (apex A') k (base ≫ inclusion A') h' g'
  let n := coherentUnstraighteningMap base a
  let Pₖ := (Over.map k).obj P
  let mₖ := probeMkEquiv Pₖ _ m
  let nₖ := probeMkEquiv Pₖ _ (m ≫ n)
  have hnₖ : nₖ = mₖ ≫ n := Over.OverMorphism.ext rfl
  let j := coherentRealization.map (simplicialJoinInl P.left (Δ[0] : SSet.{u}))
  let leg := pushout.inl j (coherentRealization.map P.hom ≫ label)
  let legₖ := pushout.inl j (coherentRealization.map Pₖ.hom ≫ base)
  let c := (coherentUnstraighteningHomEquiv Pₖ.hom base (inclusion A) (apex A) mₖ).val
  let c' := (coherentUnstraighteningHomEquiv Pₖ.hom base (inclusion A') (apex A') nₖ).val
  have hc' : c' = c ≫ Correspondence.map a :=
    (congrArg (fun z ↦ (coherentUnstraighteningHomEquiv Pₖ.hom base (inclusion A') (apex A') z).val)
      hnₖ).trans (classifyUnstraighteningMap Pₖ.hom base mₖ a)
  have hlegs : legₖ ≫ c = leg ≫ g.val :=
    (coherentUnstraighteningHomEquiv_coneLeg Pₖ.hom base (inclusion A) (apex A) mₖ).trans
      (coordinateProbeEquiv_coneLeg P label i (apex A) k (base ≫ inclusion A) h g).symm
  have hlegs' : leg ≫ g'.val = legₖ ≫ c' :=
    (congrArg (leg ≫ ·) hg).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Correspondence.map a) hlegs.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (legₖ ≫ ·) hc'.symm))))
  change m' = m ≫ n
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change m'.left ≫ unstraighteningSliceLeg (base ≫ inclusion A') (apex A') =
      (m ≫ n).left ≫ unstraighteningSliceLeg (base ≫ inclusion A') (apex A')
    apply (simplicialOvercategoryHomEquiv
      (coherentUnstraighteningNervePoint (D := asSCat A') (apex A')) P.left).injective
    apply Subtype.ext
    apply (coherentRealizationAdjunction.homEquiv _ (asSCat A')).symm.injective
    exact (coordinateProbeEquiv_coneLeg P label i' (apex A') k (base ≫ inclusion A') h' g').symm.trans
      (hlegs'.trans (coherentUnstraighteningHomEquiv_coneLeg Pₖ.hom base (inclusion A') (apex A') nₖ))
  · exact (Over.w m').trans (Over.w (m ≫ n)).symm


private theorem exteriorProductOverProbeEquiv_eq {P : Over (S ⊗ T)}
    (m : P ⟶ (exteriorProduct F G).unstraightening (exteriorProductLabel φ ψ)) :
    exteriorProductOverProbeEquiv F G φ ψ P m =
      m ≫ (coherentUnstraighteningExteriorProductIso F G φ ψ).hom := by
  change _ = m ≫ exteriorProductOverProbeEquiv F G φ ψ _ (𝟙 _)
  simpa only [Category.comp_id] using exteriorProductOverProbeEquiv_comp F G φ ψ m (𝟙 _)


set_option backward.isDefEq.respectTransparency false in
private theorem exteriorProductComparison_map_snd {F' : SimplicialPresheaf B} {G' : SimplicialPresheaf B'}
    (a : SimplicialPresheafDiagram.mk (exteriorProduct F G) ⟶
      SimplicialPresheafDiagram.mk (exteriorProduct F' G'))
    (b : SimplicialPresheafDiagram.mk G ⟶ SimplicialPresheafDiagram.mk G')
    (ha : ∀ x : SimplicialCategoryProduct.obj B B',
      SimplicialPresheafDiagram.component a x ≫ snd _ _ =
        snd _ _ ≫ SimplicialPresheafDiagram.component b x.2) :
    Correspondence.map a ≫ exteriorProductComparison F' G' ≫ SimplicialCategoryProduct.π₂ _ _ =
      exteriorProductComparison F G ≫ SimplicialCategoryProduct.π₂ _ _ ≫ Correspondence.map b := by
  let l := Correspondence.map a ≫ exteriorProductComparison F' G' ≫ SimplicialCategoryProduct.π₂ _ _
  let r := exteriorProductComparison F G ≫ SimplicialCategoryProduct.π₂ _ _ ≫ Correspondence.map b
  have ho (z : asSCat (exteriorProduct F G)) : l.obj z = r.obj z := by
    cases z <;> rfl
  refine EnrichedFunctor.ext SSet.{u} (F := l) (G := r) ho ?_
  intro x y
  cases x <;> cases y
  case some.none x =>
    change ((SimplicialPresheafDiagram.component a x ≫ (𝟙 _ ≫ snd _ _)) ≫ 𝟙 _) =
      ((𝟙 _ ≫ (snd _ _ ≫ SimplicialPresheafDiagram.component b x.2)) ≫ 𝟙 _)
    simpa only [Category.comp_id, Category.id_comp] using ha x
  all_goals rfl

set_option maxHeartbeats 600000 in
private theorem exteriorProductProjection_snd {F' : SimplicialPresheaf B} {G' : SimplicialPresheaf B'}
    (a : SimplicialPresheafDiagram.mk (exteriorProduct F G) ⟶
      SimplicialPresheafDiagram.mk (exteriorProduct F' G'))
    (b : SimplicialPresheafDiagram.mk G ⟶ SimplicialPresheafDiagram.mk G')
    (ha : Correspondence.map a ≫ exteriorProductComparison F' G' ≫ SimplicialCategoryProduct.π₂ _ _ =
      exteriorProductComparison F G ≫ SimplicialCategoryProduct.π₂ _ _ ≫ Correspondence.map b) :
    (coherentUnstraighteningMap (exteriorProductLabel φ ψ) a).left ≫
        (coherentUnstraighteningExteriorProductIso F' G' φ ψ).hom.left ≫ snd _ _ =
      (coherentUnstraighteningExteriorProductIso F G φ ψ).hom.left ≫ snd _ _ ≫
        (coherentUnstraighteningMap ψ b).left := by
  let label := exteriorProductLabel φ ψ
  let P := (exteriorProduct F G).unstraightening label
  let Q := (exteriorProduct F' G').unstraightening label
  let α := coherentUnstraighteningMap label a
  let u := exteriorProductProbeEquiv F G φ ψ P (𝟙 P)
  let v := exteriorProductProbeEquiv F' G' φ ψ P α
  have huv : v.2 = u.2 ≫ coherentUnstraighteningMap ψ b := by
    let i := SimplicialCategoryProduct.π₂ B B' ≫ inclusion G
    let i' := SimplicialCategoryProduct.π₂ B B' ≫ inclusion G'
    let m := probeMkEquiv P P (𝟙 P)
    have hm : probeMkEquiv P Q α = m ≫ α := Over.OverMorphism.ext (Category.id_comp _).symm
    have hα := classifyUnstraighteningMap P.hom label m a
    have hα' : (coherentUnstraighteningHomEquiv P.hom label (inclusion (exteriorProduct F' G'))
        (apex (exteriorProduct F' G')) (probeMkEquiv P Q α)).val =
        (coherentUnstraighteningHomEquiv P.hom label (inclusion (exteriorProduct F G))
        (apex (exteriorProduct F G)) m).val ≫ Correspondence.map a := by
      rw [hm]
      exact hα
    apply coordinateProbeEquiv_map_diagram P label (snd S T) ψ i i'
    change (coherentUnstraighteningHomEquiv P.hom label (inclusion (exteriorProduct F' G'))
        (apex (exteriorProduct F' G')) (probeMkEquiv P Q α)).val ≫
        exteriorProductComparison F' G' ≫ SimplicialCategoryProduct.π₂ _ _ =
      ((coherentUnstraighteningHomEquiv P.hom label (inclusion (exteriorProduct F G))
        (apex (exteriorProduct F G)) m).val ≫
          exteriorProductComparison F G ≫ SimplicialCategoryProduct.π₂ _ _) ≫ Correspondence.map b
    rw [hα', Category.assoc, ha, Category.assoc, Category.assoc]
  have hv : (overExteriorProductHomEquiv (F'.unstraightening φ) (G'.unstraightening ψ) P
      (α ≫ (coherentUnstraighteningExteriorProductIso F' G' φ ψ).hom)).2 = v.2 := by
    rw [← exteriorProductOverProbeEquiv_eq]
    exact congrArg Prod.snd ((overExteriorProductHomEquiv _ _ P).apply_symm_apply v)
  have hu : (overExteriorProductHomEquiv (F.unstraightening φ) (G.unstraightening ψ) P
      (coherentUnstraighteningExteriorProductIso F G φ ψ).hom).2 = u.2 := by
    rw [← Category.id_comp (coherentUnstraighteningExteriorProductIso F G φ ψ).hom,
      ← exteriorProductOverProbeEquiv_eq]
    exact congrArg Prod.snd ((overExteriorProductHomEquiv _ _ P).apply_symm_apply u)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg Over.Hom.left (hv.trans (huv.trans (congrArg (· ≫ coherentUnstraighteningMap ψ b) hu.symm))))

set_option backward.isDefEq.respectTransparency false in
private theorem exteriorProductComparison_map_fst {F' : SimplicialPresheaf B} {G' : SimplicialPresheaf B'}
    (a : SimplicialPresheafDiagram.mk (exteriorProduct F G) ⟶
      SimplicialPresheafDiagram.mk (exteriorProduct F' G'))
    (b : SimplicialPresheafDiagram.mk F ⟶ SimplicialPresheafDiagram.mk F')
    (ha : ∀ x : SimplicialCategoryProduct.obj B B',
      SimplicialPresheafDiagram.component a x ≫ fst _ _ =
        fst _ _ ≫ SimplicialPresheafDiagram.component b x.1) :
    Correspondence.map a ≫ exteriorProductComparison F' G' ≫ SimplicialCategoryProduct.π₁ _ _ =
      exteriorProductComparison F G ≫ SimplicialCategoryProduct.π₁ _ _ ≫ Correspondence.map b := by
  let l := Correspondence.map a ≫ exteriorProductComparison F' G' ≫ SimplicialCategoryProduct.π₁ _ _
  let r := exteriorProductComparison F G ≫ SimplicialCategoryProduct.π₁ _ _ ≫ Correspondence.map b
  have ho (z : asSCat (exteriorProduct F G)) : l.obj z = r.obj z := by
    cases z <;> rfl
  refine EnrichedFunctor.ext SSet.{u} (F := l) (G := r) ho ?_
  intro x y
  cases x <;> cases y
  case some.none x =>
    change ((SimplicialPresheafDiagram.component a x ≫ (𝟙 _ ≫ fst _ _)) ≫ 𝟙 _) =
      ((𝟙 _ ≫ (fst _ _ ≫ SimplicialPresheafDiagram.component b x.1)) ≫ 𝟙 _)
    simpa only [Category.comp_id, Category.id_comp] using ha x
  all_goals rfl

set_option maxHeartbeats 600000 in
private theorem exteriorProductProjection_fst {F' : SimplicialPresheaf B} {G' : SimplicialPresheaf B'}
    (a : SimplicialPresheafDiagram.mk (exteriorProduct F G) ⟶
      SimplicialPresheafDiagram.mk (exteriorProduct F' G'))
    (b : SimplicialPresheafDiagram.mk F ⟶ SimplicialPresheafDiagram.mk F')
    (ha : Correspondence.map a ≫ exteriorProductComparison F' G' ≫ SimplicialCategoryProduct.π₁ _ _ =
      exteriorProductComparison F G ≫ SimplicialCategoryProduct.π₁ _ _ ≫ Correspondence.map b) :
    (coherentUnstraighteningMap (exteriorProductLabel φ ψ) a).left ≫
        (coherentUnstraighteningExteriorProductIso F' G' φ ψ).hom.left ≫ fst _ _ =
      (coherentUnstraighteningExteriorProductIso F G φ ψ).hom.left ≫ fst _ _ ≫
        (coherentUnstraighteningMap φ b).left := by
  let label := exteriorProductLabel φ ψ
  let P := (exteriorProduct F G).unstraightening label
  let Q := (exteriorProduct F' G').unstraightening label
  let α := coherentUnstraighteningMap label a
  let u := exteriorProductProbeEquiv F G φ ψ P (𝟙 P)
  let v := exteriorProductProbeEquiv F' G' φ ψ P α
  have huv : v.1 = u.1 ≫ coherentUnstraighteningMap φ b := by
    let i := SimplicialCategoryProduct.π₁ B B' ≫ inclusion F
    let i' := SimplicialCategoryProduct.π₁ B B' ≫ inclusion F'
    let m := probeMkEquiv P P (𝟙 P)
    have hm : probeMkEquiv P Q α = m ≫ α := Over.OverMorphism.ext (Category.id_comp _).symm
    have hα := classifyUnstraighteningMap P.hom label m a
    have hα' : (coherentUnstraighteningHomEquiv P.hom label (inclusion (exteriorProduct F' G'))
        (apex (exteriorProduct F' G')) (probeMkEquiv P Q α)).val =
        (coherentUnstraighteningHomEquiv P.hom label (inclusion (exteriorProduct F G))
        (apex (exteriorProduct F G)) m).val ≫ Correspondence.map a := by
      rw [hm]
      exact hα
    apply coordinateProbeEquiv_map_diagram P label (fst S T) φ i i'
    change (coherentUnstraighteningHomEquiv P.hom label (inclusion (exteriorProduct F' G'))
        (apex (exteriorProduct F' G')) (probeMkEquiv P Q α)).val ≫
        exteriorProductComparison F' G' ≫ SimplicialCategoryProduct.π₁ _ _ =
      ((coherentUnstraighteningHomEquiv P.hom label (inclusion (exteriorProduct F G))
        (apex (exteriorProduct F G)) m).val ≫
          exteriorProductComparison F G ≫ SimplicialCategoryProduct.π₁ _ _) ≫ Correspondence.map b
    rw [hα', Category.assoc, ha, Category.assoc, Category.assoc]
  have hv : (overExteriorProductHomEquiv (F'.unstraightening φ) (G'.unstraightening ψ) P
      (α ≫ (coherentUnstraighteningExteriorProductIso F' G' φ ψ).hom)).1 = v.1 := by
    rw [← exteriorProductOverProbeEquiv_eq]
    exact congrArg Prod.fst ((overExteriorProductHomEquiv _ _ P).apply_symm_apply v)
  have hu : (overExteriorProductHomEquiv (F.unstraightening φ) (G.unstraightening ψ) P
      (coherentUnstraighteningExteriorProductIso F G φ ψ).hom).1 = u.1 := by
    rw [← Category.id_comp (coherentUnstraighteningExteriorProductIso F G φ ψ).hom,
      ← exteriorProductOverProbeEquiv_eq]
    exact congrArg Prod.fst ((overExteriorProductHomEquiv _ _ P).apply_symm_apply u)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg Over.Hom.left (hv.trans (huv.trans (congrArg (· ≫ coherentUnstraighteningMap φ b) hu.symm))))

private theorem exteriorProductMap_action {F' : SimplicialPresheaf B} {G' : SimplicialPresheaf B'}
    (a : F.Transformation F') (b : G.Transformation G') (x y : SimplicialCategoryProduct.obj B B') :
    (exteriorProduct F G).action x y ≫
      (Transformation.mapValue a x.1 ⊗ₘ Transformation.mapValue b x.2) =
    (x ⟶[SSet.{u}] y) ◁
        (Transformation.mapValue a y.1 ⊗ₘ Transformation.mapValue b y.2) ≫
      (exteriorProduct F' G').action x y := by
  rw [exteriorProduct_action F G x y, exteriorProduct_action F' G' x y]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨h, h'⟩, ⟨v, v'⟩⟩
  have ha := ConcreteCategory.congr_hom (NatTrans.congr_app
    (Transformation.action_naturality (F := F) (G := F') a x.1 y.1) d) ⟨h, v⟩
  have hb := ConcreteCategory.congr_hom (NatTrans.congr_app
    (Transformation.action_naturality (F := G) (G := G') b x.2 y.2) d) ⟨h', v'⟩
  change ((Transformation.mapValue a x.1).app d ((F.action x.1 y.1).app d ⟨h, v⟩),
      (Transformation.mapValue b x.2).app d ((G.action x.2 y.2).app d ⟨h', v'⟩)) =
    ((F'.action x.1 y.1).app d ⟨h, (Transformation.mapValue a y.1).app d v⟩,
      (G'.action x.2 y.2).app d ⟨h', (Transformation.mapValue b y.2).app d v'⟩)
  exact Prod.ext ha hb

/-- Pair two morphisms of diagrams on their original simplicial components. -/
def SimplicialPresheaf.exteriorProductMap {F' : SimplicialPresheaf B} {G' : SimplicialPresheaf B'}
    (a : SimplicialPresheafDiagram.mk F ⟶ SimplicialPresheafDiagram.mk F')
    (b : SimplicialPresheafDiagram.mk G ⟶ SimplicialPresheafDiagram.mk G') :
    SimplicialPresheafDiagram.mk (exteriorProduct F G) ⟶
      SimplicialPresheafDiagram.mk (exteriorProduct F' G') :=
  Transformation.ofAction
    (fun x ↦ Transformation.mapValue (F := F) (G := F') a x.1 ⊗ₘ
      Transformation.mapValue (F := G) (G := G') b x.2)
    (exteriorProductMap_action (F := F) (G := G) a b)

@[simp] theorem SimplicialPresheaf.exteriorProductMap_component
    {F' : SimplicialPresheaf B} {G' : SimplicialPresheaf B'}
    (a : SimplicialPresheafDiagram.mk F ⟶ SimplicialPresheafDiagram.mk F')
    (b : SimplicialPresheafDiagram.mk G ⟶ SimplicialPresheafDiagram.mk G')
    (x : SimplicialCategoryProduct.obj B B') :
    SimplicialPresheafDiagram.component (SimplicialPresheaf.exteriorProductMap (F := F) (G := G) a b) x =
      SimplicialPresheafDiagram.component a x.1 ⊗ₘ SimplicialPresheafDiagram.component b x.2 :=
  Transformation.mapValue_ofAction _ _ _

/-- The exterior-product comparison is natural in both diagrams. -/
theorem coherentUnstraighteningExteriorProductIso_naturality
    {F' : SimplicialPresheaf B} {G' : SimplicialPresheaf B'}
    (a : SimplicialPresheafDiagram.mk F ⟶ SimplicialPresheafDiagram.mk F')
    (b : SimplicialPresheafDiagram.mk G ⟶ SimplicialPresheafDiagram.mk G') :
    (coherentUnstraighteningMap (exteriorProductLabel φ ψ)
      (SimplicialPresheaf.exteriorProductMap (F := F) (G := G) a b)).left ≫
        (coherentUnstraighteningExteriorProductIso F' G' φ ψ).hom.left =
    (coherentUnstraighteningExteriorProductIso F G φ ψ).hom.left ≫
      ((coherentUnstraighteningMap φ a).left ⊗ₘ (coherentUnstraighteningMap ψ b).left) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst]
    apply exteriorProductProjection_fst F G φ ψ _ a
    apply exteriorProductComparison_map_fst F G _ a
    intro x
    rw [SimplicialPresheaf.exteriorProductMap_component]
    exact CartesianMonoidalCategory.tensorHom_fst _ _
  · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd]
    apply exteriorProductProjection_snd F G φ ψ _ b
    apply exteriorProductComparison_map_snd F G _ b
    intro x
    rw [SimplicialPresheaf.exteriorProductMap_component]
    exact CartesianMonoidalCategory.tensorHom_snd _ _

private theorem coherentUnstraighteningPointIso_naturality {K L : SSet.{u}} (f : K ⟶ L) :
    (coherentUnstraighteningMap (𝟙 pointParameterCategory) (SimplicialPresheaf.pointParameterChange f)).left ≫
      (coherentUnstraighteningPointIso L).hom =
    (coherentUnstraighteningPointIso K).hom ≫
      (rightMappingSingular coherentRealizationObjectsIso).map f := by
  let K₀ := pointParameterPresheaf K
  let L₀ := pointParameterPresheaf L
  let label := 𝟙 pointParameterCategory
  let P := K₀.unstraightening label
  let Q := L₀.unstraightening label
  let a := SimplicialPresheaf.pointParameterChange f
  let n := coherentUnstraighteningMap label a
  let m : Over.mk P.hom ⟶ P := Over.homMk (𝟙 _) (Category.id_comp _)
  let x := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 1)
  let s : (Δ[0] : SSet.{u}) ⟶ Δ[0] := SSet.const x
  have hs : IsIso s := isIso_of_isTerminal stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀ _
  let pK := pullback.fst P.hom s
  let pL := pullback.fst Q.hom s
  let eK := K₀.unstraighteningFiberIso label x
  let eL := L₀.unstraighteningFiberIso label x
  let c := coherentUnstraighteningHomEquiv P.hom label (inclusion K₀) (apex K₀) m
  let c' := coherentUnstraighteningHomEquiv P.hom label (inclusion L₀) (apex L₀) (m ≫ n)
  have hcc' : c.val ≫ Correspondence.map a = c'.val := (classifyUnstraighteningMap P.hom label m a).symm
  have hk := coherentFirstFiberComparison_specifiedMate P.hom label x (inclusion K₀) (apex K₀) m
  have hl := coherentFirstFiberComparison_specifiedMate P.hom label x (inclusion L₀) (apex L₀) (m ≫ n)
  have he : coherentFirstFiberMap x (m ≫ n) ≫ eL.hom =
      (coherentFirstFiberMap x m ≫ eK.hom) ≫
        (rightMappingSingular coherentRealizationObjectsIso).map f := by
    apply (coherentRightMappingAdjunction.homEquiv _ _).symm.injective
    have he' := coherentRightMappingAdjunction.homEquiv_naturality_right_symm
      (coherentFirstFiberMap x m ≫ eK.hom) f
    have hc := homMap_comp (F := c.val) (G := Correspondence.map a) (H := c'.val)
      hcc' (c := old K₀ (coherentUnstraighteningLabel label x)) (d := apex K₀)
      (congrArg (fun g : pointParameterCategory ⟶ asSCat K₀ ↦
        g.obj (coherentUnstraighteningLabel label x)) c.property.1) c.property.2
      rfl rfl (congrArg (fun g : pointParameterCategory ⟶ asSCat L₀ ↦
        g.obj (coherentUnstraighteningLabel label x)) c'.property.1) c'.property.2
    have hf : homMap (Correspondence.map a) (a := old K₀ (coherentUnstraighteningLabel label x))
        (b := apex K₀) rfl rfl = f := by
      change (SimplicialPresheafDiagram.component a (coherentUnstraighteningLabel label x)) ≫ 𝟙 _ = f
      rw [Category.comp_id]
      exact SimplicialPresheaf.pointParameterChange_component f _
    rw [hf] at hc
    exact hl.trans ((congrArg (coherentFirstFiberComparison P.hom label x ≫ ·) hc.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) hk.symm).trans he'.symm)))
  have hpK : coherentFirstFiberMap x m ≫ pK = pK :=
    (firstFiberMap_fst x m).trans (Category.comp_id _)
  have hpL : coherentFirstFiberMap x (m ≫ n) ≫ pL = pK ≫ n.left := by
    rw [firstFiberMap_fst]
    change pK ≫ (𝟙 _ ≫ n.left) = _
    rw [Category.id_comp]
  change n.left ≫ ((asIso pL).inv ≫ eL.hom) = ((asIso pK).inv ≫ eK.hom) ≫ _
  apply (cancel_epi pK).mp
  have hpK' : pK ≫ (asIso pK).inv ≫ eK.hom = eK.hom := (asIso pK).hom_inv_id_assoc _
  have hpL' : pL ≫ (asIso pL).inv ≫ eL.hom = eL.hom := (asIso pL).hom_inv_id_assoc _
  have hi : coherentFirstFiberMap x m = 𝟙 _ := (cancel_mono pK).mp (hpK.trans (Category.id_comp _).symm)
  let q := (rightMappingSingular coherentRealizationObjectsIso).map f
  have ha : pK ≫ n.left ≫ (asIso pL).inv ≫ eL.hom =
      coherentFirstFiberMap x (m ≫ n) ≫ eL.hom :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ((asIso pL).inv ≫ eL.hom)) hpL.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (coherentFirstFiberMap x (m ≫ n) ≫ ·) hpL')))
  have hb : coherentFirstFiberMap x m ≫ eK.hom = eK.hom :=
    (congrArg (· ≫ eK.hom) hi).trans (Category.id_comp _)
  have hc : eK.hom ≫ q = pK ≫ ((asIso pK).inv ≫ eK.hom) ≫ q :=
    (congrArg (· ≫ q) hpK'.symm).trans (Category.assoc _ _ _)
  exact ha.trans (he.trans ((congrArg (· ≫ q) hb).trans hc))

/-- The actual unstraightening over the original base times the point. -/
abbrev coherentUnstraighteningParameterOver (F : SimplicialPresheaf B) (φ : coherentRealization.obj S ⟶ B)
    (K : SSet.{u}) :=
  (exteriorProduct F (pointParameterPresheaf K)).unstraightening
    (exteriorProductLabel φ (𝟙 pointParameterCategory))

private theorem parameterIso_hom_over (K : SSet.{u}) :
    (coherentUnstraighteningParameterIso F φ K).hom ≫ fst _ _ ≫ (F.unstraightening φ).hom =
      (coherentUnstraighteningParameterOver F φ K).hom ≫ fst S Δ[0] := by
  let e := coherentUnstraighteningExteriorProductIso F (pointParameterPresheaf K) φ
    (𝟙 pointParameterCategory)
  have he : e.hom.left ≫ ((F.unstraightening φ).hom ⊗ₘ
      ((pointParameterPresheaf K).unstraightening (𝟙 pointParameterCategory)).hom) =
      (coherentUnstraighteningParameterOver F φ K).hom := Over.w e.hom
  have h := congrArg (fun m : (coherentUnstraighteningParameterOver F φ K).left ⟶ S ⊗ Δ[0] ↦ m ≫ fst S Δ[0]) he
  simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst] at h
  unfold coherentUnstraighteningParameterIso
  rw [Iso.trans_hom, Category.assoc]
  change e.hom.left ≫ ((F.unstraightening φ).left ◁ (coherentUnstraighteningPointIso K).hom) ≫
    fst _ _ ≫ (F.unstraightening φ).hom = _
  rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  exact h



/-- The point specialization is an isomorphism over the original base, with
structure map the first projection followed by the original unstraightening. -/
def coherentUnstraighteningParameterOverIso (K : SSet.{u}) :
    (Over.map (fst S (Δ[0] : SSet.{u}))).obj (coherentUnstraighteningParameterOver F φ K) ≅
      Over.mk (fst (F.unstraightening φ).left
        ((rightMappingSingular coherentRealizationObjectsIso).obj K) ≫ (F.unstraightening φ).hom) :=
  Over.isoMk (coherentUnstraighteningParameterIso F φ K) (parameterIso_hom_over F φ K)

private theorem parameterIso_fst (K : SSet.{u}) :
    (coherentUnstraighteningParameterIso F φ K).hom ≫ fst _ _ =
      (coherentUnstraighteningExteriorProductIso F (pointParameterPresheaf K)
        φ (𝟙 pointParameterCategory)).hom.left ≫ fst _ _ := by
  unfold coherentUnstraighteningParameterIso
  rw [Iso.trans_hom, Category.assoc]
  exact congrArg (_ ≫ ·) (CartesianMonoidalCategory.whiskerLeft_fst _ _)

private theorem parameterIso_snd (K : SSet.{u}) :
    (coherentUnstraighteningParameterIso F φ K).hom ≫ snd _ _ =
      (coherentUnstraighteningExteriorProductIso F (pointParameterPresheaf K)
        φ (𝟙 pointParameterCategory)).hom.left ≫ snd _ _ ≫ (coherentUnstraighteningPointIso K).hom := by
  unfold coherentUnstraighteningParameterIso
  rw [Iso.trans_hom, Category.assoc]
  exact congrArg (_ ≫ ·) (CartesianMonoidalCategory.whiskerLeft_snd _ _)

private def unstraighteningParameterTransport {K L : SSet.{u}} {G₀ : SimplicialPresheaf B}
    (a : SimplicialPresheafDiagram.mk (exteriorProduct F (pointParameterPresheaf K)) ⟶
      SimplicialPresheafDiagram.mk (exteriorProduct G₀ (pointParameterPresheaf L))) :
    (F.unstraightening φ).left ⊗ (rightMappingSingular coherentRealizationObjectsIso).obj K ⟶
      (G₀.unstraightening φ).left ⊗ (rightMappingSingular coherentRealizationObjectsIso).obj L :=
  (coherentUnstraighteningParameterIso F φ K).inv ≫
    (coherentUnstraighteningMap (exteriorProductLabel φ (𝟙 pointParameterCategory)) a).left ≫
      (coherentUnstraighteningParameterIso G₀ φ L).hom

private theorem unstraighteningParameterTransport_comp {K L M : SSet.{u}} {G₀ H : SimplicialPresheaf B}
    (a : SimplicialPresheafDiagram.mk (exteriorProduct F (pointParameterPresheaf K)) ⟶
      SimplicialPresheafDiagram.mk (exteriorProduct G₀ (pointParameterPresheaf L)))
    (b : SimplicialPresheafDiagram.mk (exteriorProduct G₀ (pointParameterPresheaf L)) ⟶
      SimplicialPresheafDiagram.mk (exteriorProduct H (pointParameterPresheaf M))) :
    unstraighteningParameterTransport F φ (a ≫ b) =
      unstraighteningParameterTransport F φ a ≫ unstraighteningParameterTransport G₀ φ b := by
  unfold unstraighteningParameterTransport
  have h := (coherentUnstraighteningFunctor (exteriorProductLabel φ (𝟙 pointParameterCategory))).map_comp a b
  change coherentUnstraighteningMap _ (a ≫ b) = coherentUnstraighteningMap _ a ≫ coherentUnstraighteningMap _ b at h
  rw [h]
  simp [Category.assoc]

private theorem unstraighteningParameterTransport_fst {K L : SSet.{u}} {G₀ : SimplicialPresheaf B}
    (a : SimplicialPresheafDiagram.mk (exteriorProduct F (pointParameterPresheaf K)) ⟶
      SimplicialPresheafDiagram.mk (exteriorProduct G₀ (pointParameterPresheaf L)))
    (b : SimplicialPresheafDiagram.mk F ⟶ SimplicialPresheafDiagram.mk G₀)
    (h : ∀ x : SimplicialCategoryProduct.obj B pointParameterCategory,
      SimplicialPresheafDiagram.component a x ≫ fst _ _ =
        fst _ _ ≫ SimplicialPresheafDiagram.component b x.1) :
    unstraighteningParameterTransport F φ a ≫ fst _ _ = fst _ _ ≫ (coherentUnstraighteningMap φ b).left := by
  have hp := exteriorProductProjection_fst F (pointParameterPresheaf K) φ
    (𝟙 pointParameterCategory) a b
    (exteriorProductComparison_map_fst F (pointParameterPresheaf K) a b h)
  simp only [unstraighteningParameterTransport, Category.assoc, parameterIso_fst]
  rw [hp]
  let e := coherentUnstraighteningParameterIso F φ K
  let n := (coherentUnstraighteningMap φ b).left
  exact (congrArg (e.inv ≫ ·) (Category.assoc _ _ n).symm).trans
    ((congrArg (fun m ↦ e.inv ≫ m ≫ n) (parameterIso_fst F φ K).symm).trans
      ((congrArg (e.inv ≫ ·) (Category.assoc _ _ n)).trans (e.inv_hom_id_assoc _)))

private theorem unstraighteningParameterTransport_snd {K L : SSet.{u}} {G₀ : SimplicialPresheaf B}
    (a : SimplicialPresheafDiagram.mk (exteriorProduct F (pointParameterPresheaf K)) ⟶
      SimplicialPresheafDiagram.mk (exteriorProduct G₀ (pointParameterPresheaf L)))
    (f : K ⟶ L)
    (h : ∀ x : SimplicialCategoryProduct.obj B pointParameterCategory,
      SimplicialPresheafDiagram.component a x ≫ snd _ _ = snd _ _ ≫ f) :
    unstraighteningParameterTransport F φ a ≫ snd _ _ = snd _ _ ≫
      (rightMappingSingular coherentRealizationObjectsIso).map f := by
  have hp := exteriorProductProjection_snd F (pointParameterPresheaf K) φ
    (𝟙 pointParameterCategory) a (SimplicialPresheaf.pointParameterChange f)
    (exteriorProductComparison_map_snd F (pointParameterPresheaf K) a _ (fun x ↦ by
      rw [SimplicialPresheaf.pointParameterChange_component]
      exact h x))
  let e := coherentUnstraighteningParameterIso F φ K
  let eL := coherentUnstraighteningPointIso L
  let n := (rightMappingSingular coherentRealizationObjectsIso).map f
  calc
    _ = e.inv ≫ ((coherentUnstraighteningMap _ a).left ≫
        (coherentUnstraighteningExteriorProductIso G₀ (pointParameterPresheaf L) φ
          (𝟙 pointParameterCategory)).hom.left ≫ snd _ _) ≫ eL.hom := by
      simp only [unstraighteningParameterTransport, Category.assoc, parameterIso_snd]
      rfl
    _ = e.inv ≫ ((coherentUnstraighteningExteriorProductIso F (pointParameterPresheaf K)
          φ (𝟙 pointParameterCategory)).hom.left ≫ snd _ _ ≫
        (coherentUnstraighteningMap (𝟙 pointParameterCategory)
          (SimplicialPresheaf.pointParameterChange f)).left) ≫ eL.hom :=
      congrArg (fun m ↦ e.inv ≫ m ≫ eL.hom) hp
    _ = e.inv ≫ (e.hom ≫ snd _ _) ≫ n := by
      let e₀ := coherentUnstraighteningExteriorProductIso F (pointParameterPresheaf K) φ
        (𝟙 pointParameterCategory)
      have hn := coherentUnstraighteningPointIso_naturality f
      simp only [Category.assoc]
      exact (congrArg (fun m ↦ e.inv ≫ e₀.hom.left ≫ snd _ _ ≫ m) hn).trans
        (congrArg (e.inv ≫ ·)
          ((Category.assoc _ _ n).symm.trans
            ((congrArg (· ≫ n) (parameterIso_snd F φ K).symm).trans (Category.assoc _ _ n))))
    _ = _ := (congrArg (e.inv ≫ ·) (Category.assoc _ _ n)).trans (e.inv_hom_id_assoc _)

private theorem unstraighteningParameterTransport_change {K L : SSet.{u}} (f : K ⟶ L) :
    unstraighteningParameterTransport F φ (SimplicialPresheaf.parameterChange F f) =
      (F.unstraightening φ).left ◁ (rightMappingSingular coherentRealizationObjectsIso).map f := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [unstraighteningParameterTransport_fst F φ _ (𝟙 _) (fun x ↦ by
      rw [SimplicialPresheaf.parameterChange_component, SimplicialPresheafDiagram.component_id,
        Category.comp_id]
      exact CartesianMonoidalCategory.whiskerLeft_fst _ _)]
    have h := (coherentUnstraighteningFunctor φ).map_id (SimplicialPresheafDiagram.mk F)
    change coherentUnstraighteningMap φ (𝟙 (SimplicialPresheafDiagram.mk F)) = 𝟙 _ at h
    rw [h]
    exact (Category.comp_id _).trans (CartesianMonoidalCategory.whiskerLeft_fst _ _).symm
  · simpa only [CartesianMonoidalCategory.whiskerLeft_snd] using
      (unstraighteningParameterTransport_snd F φ (SimplicialPresheaf.parameterChange F f) f (fun x ↦ by
        rw [SimplicialPresheaf.parameterChange_component]
        exact CartesianMonoidalCategory.whiskerLeft_snd _ _))

/-- The original slice evaluation attached to a transformation with simplicial parameter.
It uses the canonical map to the Q-singular complex on the parameter alone. -/
def coherentUnstraighteningParameterizedMap {K : SSet.{u}} {G₀ : SimplicialPresheaf B}
    (a : SimplicialPresheaf.ParameterizedTransformation F G₀ K) :
    (F.unstraightening φ).left ⊗ K ⟶ (G₀.unstraightening φ).left :=
  (F.unstraightening φ).left ◁ coherentSingularUnit.app K ≫
    unstraighteningParameterTransport F φ a.exterior ≫ fst _ _

private theorem parameterIso_inv_over (K : SSet.{u}) :
    (coherentUnstraighteningParameterIso F φ K).inv ≫ (coherentUnstraighteningParameterOver F φ K).hom ≫ fst S Δ[0] =
      fst _ _ ≫ (F.unstraightening φ).hom := by
  rw [← parameterIso_hom_over F φ K, Iso.inv_hom_id_assoc]

theorem coherentUnstraighteningParameterizedMap_over {K : SSet.{u}} {G₀ : SimplicialPresheaf B}
    (a : SimplicialPresheaf.ParameterizedTransformation F G₀ K) :
    coherentUnstraighteningParameterizedMap F φ a ≫ (G₀.unstraightening φ).hom =
      fst _ _ ≫ (F.unstraightening φ).hom := by
  let m := coherentUnstraighteningMap (exteriorProductLabel φ (𝟙 pointParameterCategory)) a.exterior
  have hm : m.left ≫ (coherentUnstraighteningParameterOver G₀ φ K).hom = (coherentUnstraighteningParameterOver F φ K).hom := Over.w m
  simp only [coherentUnstraighteningParameterizedMap, unstraighteningParameterTransport,
    Category.assoc, parameterIso_hom_over]
  change _ ◁ _ ≫ _ ≫ m.left ≫ (coherentUnstraighteningParameterOver G₀ φ K).hom ≫ fst S Δ[0] = _
  rw [← Category.assoc m.left, hm, parameterIso_inv_over]
  simp [CartesianMonoidalCategory.whiskerLeft_fst_assoc]

/-- Evaluation over the fixed base, with the parameter carried by the projection. -/
abbrev SliceParameterizedMap (A B : Over S) (K : SSet.{u}) :=
  { f : A.left ⊗ K ⟶ B.left // f ≫ B.hom = fst _ _ ≫ A.hom }

namespace SliceParameterizedMap

variable {A B C : Over S} {K L : SSet.{u}}

/-- The parameter-independent identity in the slice. -/
@[expose] def id (A : Over S) (K : SSet.{u}) : SliceParameterizedMap A A K :=
  ⟨fst _ _, rfl⟩

/-- Compose two slice maps using the same value of the parameter. -/
@[expose] def comp (a : SliceParameterizedMap A B K) (b : SliceParameterizedMap B C K) :
    SliceParameterizedMap A C K :=
  ⟨lift a.val (snd _ _) ≫ b.val, by
    rw [Category.assoc, b.property, CartesianMonoidalCategory.lift_fst_assoc, a.property]⟩

@[expose] def reparameterize (f : K ⟶ L) (m : SliceParameterizedMap A B L) :
    SliceParameterizedMap A B K :=
  ⟨A.left ◁ f ≫ m.val, by
    rw [Category.assoc, m.property, CartesianMonoidalCategory.whiskerLeft_fst_assoc]⟩

end SliceParameterizedMap

/-- The actual simplicial mapping object in the slice. -/
@[expose] def sliceEnrichedMapping (A B : Over S) : SSet.{u} where
  obj d := SliceParameterizedMap A B (stdSimplex.obj d.unop)
  map f := ↾(SliceParameterizedMap.reparameterize (stdSimplex.map f.unop))
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    change _ ◁ stdSimplex.map (𝟙 d).unop ≫ a.val = a.val
    simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    change _ ◁ stdSimplex.map (f ≫ g).unop ≫ a.val =
      _ ◁ stdSimplex.map g.unop ≫ _ ◁ stdSimplex.map f.unop ≫ a.val
    simp [Category.assoc]

theorem coherentUnstraighteningParameterizedMap_reparameterize {K L : SSet.{u}} {G₀ : SimplicialPresheaf B}
    (f : K ⟶ L) (a : SimplicialPresheaf.ParameterizedTransformation F G₀ L) :
    coherentUnstraighteningParameterizedMap F φ (a.reparameterize f) =
      (F.unstraightening φ).left ◁ f ≫ coherentUnstraighteningParameterizedMap F φ a := by
  have h := congrArg (unstraighteningParameterTransport F φ)
    (SimplicialPresheaf.ParameterizedTransformation.exterior_reparameterize f a)
  rw [unstraighteningParameterTransport_comp, unstraighteningParameterTransport_comp,
    unstraighteningParameterTransport_change, unstraighteningParameterTransport_change] at h
  have h' := congrArg (· ≫ fst _ _) h
  simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst] at h'
  unfold coherentUnstraighteningParameterizedMap
  rw [h']
  simp only [← whiskerLeft_comp_assoc]
  exact congrArg (fun m ↦ (F.unstraightening φ).left ◁ m ≫ _)
    (coherentSingularUnit.naturality f).symm

/-- The actual map between the simplicial mapping objects induced by unstraightening. -/
def coherentUnstraighteningEnrichedHom {G₀ : SimplicialPresheaf B} :
    SimplicialPresheaf.enrichedMapping F G₀ ⟶
      sliceEnrichedMapping (F.unstraightening φ) (G₀.unstraightening φ) where
  app _ := ↾(fun a ↦
    ⟨coherentUnstraighteningParameterizedMap F φ a, coherentUnstraighteningParameterizedMap_over F φ a⟩)
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    exact coherentUnstraighteningParameterizedMap_reparameterize F φ (stdSimplex.map f.unop) a

/-- A simplex of the enriched map is evaluated on the standard simplex
by the actual parameterized unstraightening map. -/
@[simp] theorem coherentUnstraighteningEnrichedHom_app_val {G₀ : SimplicialPresheaf B}
    (d : SimplexCategoryᵒᵖ) (a : F.ParameterizedTransformation G₀ (stdSimplex.obj d.unop)) :
    ((coherentUnstraighteningEnrichedHom F φ (G₀ := G₀)).app d a).val =
      coherentUnstraighteningParameterizedMap F φ a := (rfl)

theorem coherentUnstraighteningParameterizedMap_id (K : SSet.{u}) :
    coherentUnstraighteningParameterizedMap F φ (SimplicialPresheaf.ParameterizedTransformation.id F K) = fst _ _ := by
  unfold coherentUnstraighteningParameterizedMap
  rw [SimplicialPresheaf.ParameterizedTransformation.exterior_id]
  have h := (coherentUnstraighteningFunctor (exteriorProductLabel φ (𝟙 pointParameterCategory))).map_id
      (SimplicialPresheafDiagram.mk (exteriorProduct F (pointParameterPresheaf K)))
  change coherentUnstraighteningMap _ (𝟙 _) = 𝟙 _ at h
  simp [unstraighteningParameterTransport, h, CartesianMonoidalCategory.whiskerLeft_fst]

theorem coherentUnstraighteningParameterizedMap_comp {K : SSet.{u}} {G₀ H : SimplicialPresheaf B}
    (a : SimplicialPresheaf.ParameterizedTransformation F G₀ K)
    (b : SimplicialPresheaf.ParameterizedTransformation G₀ H K) :
    coherentUnstraighteningParameterizedMap F φ (a.comp b) =
      lift (coherentUnstraighteningParameterizedMap F φ a) (snd _ _) ≫
        coherentUnstraighteningParameterizedMap G₀ φ b := by
  let v := unstraighteningParameterTransport F φ a.exterior
  let η : K ⟶ (rightMappingSingular coherentRealizationObjectsIso).obj K := coherentSingularUnit.app K
  have hs : v ≫ snd _ _ = snd _ _ := by
    have hh := unstraighteningParameterTransport_snd F φ a.exterior (𝟙 K) (fun x ↦ by
      rw [SimplicialPresheaf.ParameterizedTransformation.exterior_component, Category.comp_id]
      exact lift_snd _ _)
    have hId := (rightMappingSingular coherentRealizationObjectsIso).map_id K
    simpa only [hId, Category.comp_id] using hh
  have he :
      lift (coherentUnstraighteningParameterizedMap F φ a) (snd _ _) ≫ (G₀.unstraightening φ).left ◁ η =
      (F.unstraightening φ).left ◁ η ≫ v := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst, lift_fst]
      rfl
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.lift_snd_assoc,
        hs]
  change (F.unstraightening φ).left ◁ η ≫
      unstraighteningParameterTransport F φ (a.comp b).exterior ≫ fst _ _ =
    lift (coherentUnstraighteningParameterizedMap F φ a) (snd _ _) ≫
      ((G₀.unstraightening φ).left ◁ η ≫ unstraighteningParameterTransport G₀ φ b.exterior ≫ fst _ _)
  rw [SimplicialPresheaf.ParameterizedTransformation.exterior_comp,
    unstraighteningParameterTransport_comp]
  let w := unstraighteningParameterTransport G₀ φ b.exterior ≫ fst _ _
  calc
    _ = ((F.unstraightening φ).left ◁ η ≫ v) ≫ w := by
      simp only [Category.assoc, v, w]
    _ = (lift (coherentUnstraighteningParameterizedMap F φ a) (snd _ _) ≫
        (G₀.unstraightening φ).left ◁ η) ≫ w := congrArg (· ≫ w) he.symm
    _ = _ := Category.assoc _ _ _

set_option maxHeartbeats 600000 in
/-- A unit-graded transformation gives a parameterized transformation by ignoring
the parameter. -/
@[expose] def SimplicialPresheaf.ParameterizedTransformation.ofTransformation {G₀ : SimplicialPresheaf B}
    (K : SSet.{u}) (a : F.Transformation G₀) :
    SimplicialPresheaf.ParameterizedTransformation F G₀ K where
  app x := fst _ _ ≫ SimplicialPresheaf.Transformation.mapValue a x
  naturality x y := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨h, v, _⟩
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (SimplicialPresheaf.Transformation.action_naturality (F := F) (G := G₀) a x y) d) ⟨h, v⟩

/-- A transformation independent of its parameter is unstraightened by the
original functor on the underlying diagram morphism. -/
theorem coherentUnstraighteningParameterizedMap_ofTransformation {G₀ : SimplicialPresheaf B}
    (K : SSet.{u}) (a : SimplicialPresheafDiagram.mk F ⟶ SimplicialPresheafDiagram.mk G₀) :
    coherentUnstraighteningParameterizedMap F φ
        (SimplicialPresheaf.ParameterizedTransformation.ofTransformation F K a) =
      fst _ _ ≫ (coherentUnstraighteningMap φ a).left := by
  unfold coherentUnstraighteningParameterizedMap
  rw [unstraighteningParameterTransport_fst F φ _ a (fun x ↦ by
    rw [SimplicialPresheaf.ParameterizedTransformation.exterior_component]
    exact lift_fst _ _)]
  exact CartesianMonoidalCategory.whiskerLeft_fst_assoc _ _ _

section OppositeLabel

variable {C C' : SmallSimplicialCategory.{u}}
  (ψ₁ : EnrichedFunctor SSet.{u} (coherentRealization.obj S)ᵒᵖ C)
  (ψ₂ : EnrichedFunctor SSet.{u} (coherentRealization.obj T)ᵒᵖ C')
  (A : EnrichedFunctor SSet.{u} C SSet.{u})
  (A' : EnrichedFunctor SSet.{u} C' SSet.{u})

/-- The exterior product comparison in the printed orientation for covariant diagrams
and opposite coherent-realization labels. -/
def coherentUnstraighteningFromOppositeExteriorProductIso :
    (exteriorProduct (SimplicialPresheafDiagram.ofCovariant A).presheaf
      (SimplicialPresheafDiagram.ofCovariant A').presheaf).unstraightening
        (exteriorProductLabel (coherentBaseFromOpposite ψ₁) (coherentBaseFromOpposite ψ₂)) ≅
    overExteriorProduct (coherentUnstraighteningFromOpposite ψ₁ A)
      (coherentUnstraighteningFromOpposite ψ₂ A') :=
  coherentUnstraighteningExteriorProductIso _ _ _ _

/-- The actual simplicial mapping map in the printed orientation. -/
def coherentUnstraighteningFromOppositeEnrichedHom
    (E : EnrichedFunctor SSet.{u} C SSet.{u}) :
    SimplicialPresheaf.enrichedMapping (SimplicialPresheafDiagram.ofCovariant A).presheaf
      (SimplicialPresheafDiagram.ofCovariant E).presheaf ⟶
    sliceEnrichedMapping (coherentUnstraighteningFromOpposite ψ₁ A)
      (coherentUnstraighteningFromOpposite ψ₁ E) :=
  coherentUnstraighteningEnrichedHom _ _

end OppositeLabel

end

end HigherToposTheory
