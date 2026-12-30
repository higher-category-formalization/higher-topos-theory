module

import all HigherToposTheory.Chapter5.CoherentForwardHomTriangle
import all HigherToposTheory.Chapter5.CoherentNervePostcomposition
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap vertex)
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "H" => SimplicialGeometricHomotopyCategory
local notation "N" => simplicialNerveFunctor
local notation "gv" => SimplicialMap.homotopyEnrichmentVertex
local notation "nv" => coherentNerveVertexEquiv
local notation "pt" => homotopyEnrichmentEdge

variable {C : SmallSimplicialCategory.{u}}

private abbrev nativePrecompose {a b : C} (p : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b)) (d : C) :=
  eHomWhiskerRight SSet.{u} (ForgetEnrichment.homOf SSet.{u} p) (ForgetEnrichment.of SSet.{u} d)

private theorem localized_nativePrecompose {a b : C} (p : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b)) (c : C) :
    homotopyHomPrecompose (C := simplicialGeometricHomotopyEnrichment C)
      (Functor.LaxMonoidal.ε Q ≫ (Q).map p) c = (Q).map (nativePrecompose p c) := by
  let X := a ⟶[SSet.{u}] b
  let Y := b ⟶[SSet.{u}] c
  change (λ_ ((Q).obj Y)).inv ≫ (Functor.LaxMonoidal.ε Q ≫ (Q).map p) ▷ (Q).obj Y ≫
    Functor.LaxMonoidal.μ Q X Y ≫ (Q).map (eComp SSet.{u} a b c) =
      (Q).map ((λ_ Y).inv ≫ p ▷ Y ≫ eComp SSet.{u} a b c)
  rw [comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.LaxMonoidal.left_unitality_inv_assoc]
  simp only [Functor.map_comp]

private theorem normalizedPrecompose_naturality {A B : Type u} [EnrichedCategory H A]
    [EnrichedCategory H B] (F : EnrichedFunctor H A B) {a b c : A} {a' b' c' : B}
    (ha : F.obj a = a') (hb : F.obj b = b') (hc : F.obj c = c')
    (p : 𝟙_ H ⟶ (a ⟶[H] b)) :
    homotopyHomPrecompose p c ≫ (F.map a c ≫ eqToHom (congrArg₂ (fun a b : B ↦ a ⟶[H] b) ha hc)) =
      (F.map b c ≫ eqToHom (congrArg₂ (fun a b : B ↦ a ⟶[H] b) hb hc)) ≫
        homotopyHomPrecompose (p ≫ F.map a b ≫ eqToHom (congrArg₂ (fun a b : B ↦ a ⟶[H] b) ha hb)) c' := by
  subst a' b' c'
  simp only [eqToHom_refl, Category.comp_id]
  change ((λ_ _).inv ≫ p ▷ _ ≫ eComp H a b c) ≫ F.map a c =
    F.map b c ≫ (λ_ _).inv ≫ (p ≫ F.map a b) ▷ _ ≫ eComp H _ _ _
  simp only [Category.assoc, F.map_comp, leftUnitor_inv_naturality_assoc,
    ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.comp_id]

/-- The evaluated map to the geometric Hom of the original target. -/
def evaluatedGeometricHom {T : SSet.{u}} [T.Quasicategory] (f : (N).obj C ⟶ T)
    (a b : (N).obj C _⦋0⦌) (h : IsIso (coherentNerveRightMappingToHom a b)) :
    (Q).obj (nv C a ⟶[SSet.{u}] nv C b) ⟶ (gv T (f.app _ a) ⟶[H] gv T (f.app _ b)) :=
  evaluatedEnrichedHom f a b h ≫ (rightMappingSpaceHomotopyIso (f.app _ a) (f.app _ b)).hom

private theorem counit_precompose (x y z : (N).obj C _⦋0⦌) (e : Edge x y) :
    homotopyHomPrecompose (pt e) (gv ((N).obj C) z) ≫ (Q).map (counitHom (x := x) (y := z)) =
      (Q).map (counitHom (x := y) (y := z)) ≫ (Q).map (nativePrecompose (coherentNerveEdgePoint e) (nv C z)) := by
  let F := simplicialGeometricHomotopyFunctor (coherentRealizationAdjunction.counit.app C)
  have h (a b : (N).obj C _⦋0⦌) : (Q).map (counitHom (x := a) (y := b)) =
      F.map (gv ((N).obj C) a) (gv ((N).obj C) b) ≫ eqToHom (congrArg₂
        (fun l r : simplicialGeometricHomotopyEnrichment C ↦ l ⟶[H] r)
        (coherentNerveVertexEquiv_apply a).symm (coherentNerveVertexEquiv_apply b).symm) := by
    change (Q).map ((coherentRealizationAdjunction.counit.app C).map _ _ ≫ eqToHom _) = _
    rw [Functor.map_comp, eqToHom_map, simplicialGeometricHomotopyFunctor_map]
  have he := normalizedPrecompose_naturality F (coherentNerveVertexEquiv_apply x).symm
    (coherentNerveVertexEquiv_apply y).symm (coherentNerveVertexEquiv_apply z).symm (pt e)
  rw [← h x z, ← h y z, ← h x y, edgePoint_counit,
    localized_nativePrecompose] at he
  exact he

/-- Precomposing with the supplied edge commutes with the evaluated Hom
comparison. -/
theorem evaluatedGeometricHom_precompose {T : SSet.{u}} [T.Quasicategory] [((N).obj C).Quasicategory]
    (f : (N).obj C ⟶ T) {x y : (N).obj C _⦋0⦌} (e : Edge x y) (z : (N).obj C _⦋0⦌)
    (hx : IsIso (coherentNerveRightMappingToHom x z))
    (hy : IsIso (coherentNerveRightMappingToHom y z)) :
    evaluatedGeometricHom f y z hy ≫
        homotopyHomPrecompose (pt (e.map f)) (gv T (f.app _ z)) =
      (Q).map (nativePrecompose (coherentNerveEdgePoint e) (nv C z)) ≫
        evaluatedGeometricHom f x z hx := by
  let i := (rightMappingSpaceHomotopyIso y z).hom
  let m := (Q).map (counitHom (x := y) (y := z))
  have : IsIso (i ≫ m) := by
    change IsIso ((rightMappingSpaceHomotopyIso y z).hom ≫ (Q).map (counitHom (x := y) (y := z)))
    rw [← coherentNerveRightMappingToHom_eq_homotopy]
    exact hy
  let : IsIso m := IsIso.of_isIso_comp_left i m
  apply (cancel_epi m).1
  have normal (a : (N).obj C _⦋0⦌) (ha : IsIso (coherentNerveRightMappingToHom a z)) :
      (Q).map (counitHom (x := a) (y := z)) ≫ evaluatedGeometricHom f a z ha = homotopyHomMap f rfl rfl := by
    apply (cancel_epi (rightMappingSpaceHomotopyIso a z).hom).1
    rw [← Category.assoc, ← coherentNerveRightMappingToHom_eq_homotopy]
    simp only [evaluatedGeometricHom, evaluatedEnrichedHom, Category.assoc, IsIso.hom_inv_id_assoc,
      rightMappingSpaceHomotopyIso_naturality]
  calc
    m ≫ evaluatedGeometricHom f y z hy ≫ _ = homotopyHomMap f rfl rfl ≫ _ := by
      rw [← Category.assoc m, normal]
    _ = homotopyHomPrecompose (pt e) (gv ((N).obj C) z) ≫ homotopyHomMap f rfl rfl :=
      by simpa only [eEdge, eVertex, homotopyHomPrecompose] using (preHom_map f e z).symm
    _ = m ≫ (Q).map (nativePrecompose (coherentNerveEdgePoint e) (nv C z)) ≫
        evaluatedGeometricHom f x z hx := by
      rw [← normal x hx, ← Category.assoc, counit_precompose x y z e, Category.assoc]

/-- Precomposition in the geometric Hom by an edge with an inverse
is invertible. -/
theorem isIso_geometric_precompose_of_inverse {T : SSet.{u}} [T.Quasicategory]
    {x y : T _⦋0⦌} {e : Edge x y} (i : e.InvStruct) (z : T _⦋0⦌) :
    IsIso (homotopyHomPrecompose (pt e) (gv T z)) := by
  let : IsIso (HomotopyCategory.homMk e) := (isIso_homMk_iff_nonempty_invStruct e).2 ⟨i⟩
  let : IsIso (eEdge e) := (isIso_eEdge_iff e).2 inferInstance
  exact isIso_preHom (eEdge e) (eVertex T z)

private theorem transportedNativePrecompose {B : SmallSimplicialCategory.{u}}
    (F : B ⟶ C) (x y z : B) {x' y' z' : C}
    (hx : F.obj x = x') (hy : F.obj y = y') (hz : F.obj z = z')
    (p : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) :
    nativePrecompose p z ≫ homMap F hx hz =
      homMap F hy hz ≫ nativePrecompose (p ≫ homMap F hx hy) z' := by
  subst x' y' z'
  simp only [homMap, eqToHom_refl, Category.comp_id]
  change ((λ_ _).inv ≫ p ▷ _ ≫ eComp SSet.{u} x y z) ≫ F.map x z =
    F.map y z ≫ (λ_ _).inv ≫ (p ≫ F.map x y) ▷ _ ≫ eComp SSet.{u} _ _ _
  simp only [Category.assoc, F.map_comp, leftUnitor_inv_naturality_assoc,
    ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.comp_id]

private theorem evaluatedGeometricHom_naturality {B : SmallSimplicialCategory.{u}} {T : SSet.{u}}
    [T.Quasicategory] (f : (N).obj C ⟶ T) (F : B ⟶ C)
    (x y : (N).obj B _⦋0⦌)
    (h : IsIso (coherentNerveRightMappingToHom x y))
    (h' : IsIso (coherentNerveRightMappingToHom (((N).map F).app _ x) (((N).map F).app _ y))) :
    (Q).map (homMap F (coherentNerveVertexEquiv_naturality F x).symm
        (coherentNerveVertexEquiv_naturality F y).symm) ≫
      evaluatedGeometricHom f (((N).map F).app _ x) (((N).map F).app _ y) h' =
    evaluatedGeometricHom ((N).map F ≫ f) x y h := by
  simp only [evaluatedGeometricHom, evaluatedEnrichedHom_naturality_assoc]
  rfl

/-- Precomposition on an evaluated pair can be checked in a locally Kan
source for the three forward Homs. -/
theorem evaluatedGeometricHom_precompose_of_restriction {B : SmallSimplicialCategory.{u}}
    [((N).obj B).Quasicategory] {T : SSet.{u}} [T.Quasicategory] (f : (N).obj C ⟶ T)
    (F : B ⟶ C) {x y : (N).obj B _⦋0⦌} (e : Edge x y) (z : (N).obj B _⦋0⦌)
    (hx : IsIso (coherentNerveRightMappingToHom x z))
    (hy : IsIso (coherentNerveRightMappingToHom y z))
    (hx' : IsIso (coherentNerveRightMappingToHom (((N).map F).app _ x) (((N).map F).app _ z)))
    (hy' : IsIso (coherentNerveRightMappingToHom (((N).map F).app _ y) (((N).map F).app _ z)))
    (hₘ : IsIso (homMap F (coherentNerveVertexEquiv_naturality F y).symm
      (coherentNerveVertexEquiv_naturality F z).symm)) :
    evaluatedGeometricHom f (((N).map F).app _ y) (((N).map F).app _ z) hy' ≫
        homotopyHomPrecompose (pt ((e.map ((N).map F)).map f)) (gv T (((N).map F ≫ f).app _ z)) =
      (Q).map (nativePrecompose (coherentNerveEdgePoint (e.map ((N).map F))) (nv C (((N).map F).app _ z))) ≫
        evaluatedGeometricHom f (((N).map F).app _ x) (((N).map F).app _ z) hx' := by
  let hx₀ := (coherentNerveVertexEquiv_naturality F x).symm
  let hy₀ := (coherentNerveVertexEquiv_naturality F y).symm
  let hz₀ := (coherentNerveVertexEquiv_naturality F z).symm
  let m := homMap F hy₀ hz₀
  let : IsIso ((Q).map m) := (Q).map_isIso m
  apply (cancel_epi ((Q).map m)).1
  rw [← Category.assoc, evaluatedGeometricHom_naturality f F y z hy hy']
  have hEdge : (e.map ((N).map F)).map f = e.map ((N).map F ≫ f) := rfl
  rw [hEdge, evaluatedGeometricHom_precompose _ _ _ hx hy, ← evaluatedGeometricHom_naturality f F x z hx hx']
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, coherentNerveEdgePoint_naturality]
  congr 2
  exact transportedNativePrecompose F _ _ _ hx₀ hy₀ hz₀ _


namespace ForwardHomTriangle

/-- The evaluated precomposition square at literal vertices. This uses the
three forward mapping objects while retaining the original source of the
evaluation. -/
theorem evaluatedPrecompose {A : SmallSimplicialCategory.{u}} {T : SSet.{u}} [T.Quasicategory]
    (f : (N).obj A ⟶ T)
    {a b c : (N).obj A _⦋0⦌} (e : Edge a b)
    (hab : (nv A a ⟶[SSet.{u}] nv A b).KanComplex)
    (hac : (nv A a ⟶[SSet.{u}] nv A c).KanComplex)
    (hbc : (nv A b ⟶[SSet.{u}] nv A c).KanComplex)
    (hb : IsIso (coherentNerveRightMappingToHom b c))
    (ha : IsIso (coherentNerveRightMappingToHom a c)) :
    evaluatedGeometricHom f b c hb ≫ homotopyHomPrecompose (pt (e.map f)) (gv T (f.app _ c)) =
      (Q).map (nativePrecompose (coherentNerveEdgePoint e) (nv A c)) ≫ evaluatedGeometricHom f a c ha := by
  let x := coherentNerveVertexEquiv A a
  let y := coherentNerveVertexEquiv A b
  let z := coherentNerveVertexEquiv A c
  let F := inclusion x y z
  let a₀ := vertex x y z .start
  let b₀ := vertex x y z .center
  let c₀ := vertex x y z .finish
  have ha₁ : (simplicialNerveFunctor.map F).app (op ⦋0⦌) a₀ = a :=
    (inclusion_vertex_start x y z).trans ((coherentNerveVertexEquiv A).symm_apply_apply a)
  have hb₁ : (simplicialNerveFunctor.map F).app (op ⦋0⦌) b₀ = b :=
    (inclusion_vertex_center x y z).trans ((coherentNerveVertexEquiv A).symm_apply_apply b)
  have hc₁ : (simplicialNerveFunctor.map F).app (op ⦋0⦌) c₀ = c :=
    (inclusion_vertex_finish x y z).trans ((coherentNerveVertexEquiv A).symm_apply_apply c)
  let : (simplicialNerveFunctor.obj (category x y z)).Quasicategory := nerve_quasicategory x y z hab hac hbc
  let : (nv _ a₀ ⟶[SSet.{u}] nv _ c₀).KanComplex := by
    simp only [a₀, c₀, vertex, Equiv.apply_symm_apply]
    change (x ⟶[SSet.{u}] z).KanComplex
    exact hac
  let : (nv _ b₀ ⟶[SSet.{u}] nv _ c₀).KanComplex := by
    simp only [b₀, c₀, vertex, Equiv.apply_symm_apply]
    change (y ⟶[SSet.{u}] z).KanComplex
    exact hbc
  let m := homMap F (coherentNerveVertexEquiv_naturality F a₀).symm
    (coherentNerveVertexEquiv_naturality F b₀).symm
  let : IsIso m := isIso_forwardHomMap x y z (a := .start) (b := .center)
    (by change IsIso (𝟙 (x ⟶[SSet.{u}] y)); infer_instance)
  have hm := isIso_forwardHomMap x y z (a := .center) (b := .finish)
    (by change IsIso (𝟙 (y ⟶[SSet.{u}] z)); infer_instance)
  let a₁ := ((N).map F).app (op ⦋0⦌) a₀
  let b₁ := ((N).map F).app (op ⦋0⦌) b₀
  let c₁ := ((N).map F).app (op ⦋0⦌) c₀
  suffices comparison : ∀ (edge : Edge a₁ b₁)
      (hbc' : IsIso (coherentNerveRightMappingToHom b₁ c₁))
      (hac' : IsIso (coherentNerveRightMappingToHom a₁ c₁)),
      evaluatedGeometricHom f b₁ c₁ hbc' ≫
        homotopyHomPrecompose (pt (edge.map f)) (gv T (f.app _ c₁)) =
      (Q).map (nativePrecompose (coherentNerveEdgePoint edge) (nv A c₁)) ≫
        evaluatedGeometricHom f a₁ c₁ hac' by
    change a₁ = a at ha₁
    change b₁ = b at hb₁
    change c₁ = c at hc₁
    rw [ha₁, hb₁, hc₁] at comparison
    exact comparison e hb ha
  intro edge hbc' hac'
  let p := coherentNerveEdgePoint edge ≫ inv m
  let e₀ := coherentNerveSimplicialEdgeOfPoint p
  have he : e₀.map ((N).map F) = edge := by
    apply coherentNerveEdgePoint_injective
    rw [coherentNerveEdgePoint_naturality, coherentNerveEdgePoint_ofPoint]
    change (coherentNerveEdgePoint edge ≫ inv m) ≫ m = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [← he]
  exact evaluatedGeometricHom_precompose_of_restriction f F e₀ c₀
    (isIso_coherentNerveRightMappingToHom _ _) (isIso_coherentNerveRightMappingToHom _ _) hac' hbc' hm

end ForwardHomTriangle


/-- Transfer the pair comparison along the supplied source and target edges.
The four vertices and both edges belong to the original enriched diagram
category. Only its forward Homs used in the two triangles must be Kan. -/
theorem evaluatedEnrichedHom_isIso_of_source_and_target {A : SmallSimplicialCategory.{u}}
    {T : SSet.{u}} [T.Quasicategory] (f : (N).obj A ⟶ T)
    {x₀ x y₀ y : (N).obj A _⦋0⦌} (source : Edge x₀ x) (target : Edge y₀ y)
    (hxx : (nv A x₀ ⟶[SSet.{u}] nv A x).KanComplex)
    (hxy₀ : (nv A x₀ ⟶[SSet.{u}] nv A y₀).KanComplex)
    (hxy₁ : (nv A x₀ ⟶[SSet.{u}] nv A y).KanComplex)
    (hxy : (nv A x ⟶[SSet.{u}] nv A y).KanComplex)
    (hyy : (nv A y₀ ⟶[SSet.{u}] nv A y).KanComplex)
    (h₀ : IsIso (coherentNerveRightMappingToHom x₀ y₀))
    (h₁ : IsIso (coherentNerveRightMappingToHom x₀ y))
    (h : IsIso (coherentNerveRightMappingToHom x y))
    (nativeSource : simplicialGeometricWeakEquivalences
      (nativePrecompose (coherentNerveEdgePoint source) (nv A y)))
    (nativeTarget : simplicialGeometricWeakEquivalences
      (enrichedHomPostcompose (nv A x₀) (coherentNerveEdgePoint target)))
    (evalSource : (source.map f).InvStruct) (evalTarget : (target.map f).InvStruct)
    (projectiveHom : IsIso (evaluatedEnrichedHom f x₀ y₀ h₀)) :
    IsIso (evaluatedEnrichedHom f x y h) := by
  let post := enrichedHomPostcompose (nv A x₀) (coherentNerveEdgePoint target)
  let postT := rightMappingSpacePostcompose (f.app _ x₀) (target.map f)
  let pre := nativePrecompose (coherentNerveEdgePoint source) (nv A y)
  let preT := homotopyHomPrecompose (pt (source.map f)) (gv T (f.app _ y))
  let : IsIso ((Q).map post) := Localization.inverts (Q) _ post nativeTarget
  let : IsIso ((Q).map postT) := isIso_geometric_rightMappingSpacePostcompose (f.app _ x₀) evalTarget
  let : IsIso ((Q).map pre) := Localization.inverts (Q) _ pre nativeSource
  let : IsIso preT := isIso_geometric_precompose_of_inverse evalSource (f.app _ y)
  have ht : (Q).map post ≫ evaluatedEnrichedHom f x₀ y h₁ =
      evaluatedEnrichedHom f x₀ y₀ h₀ ≫ (Q).map postT :=
    (ForwardHomTriangle.evaluatedPostcompose f target hxy₀ hxy₁ hyy h₀ h₁).symm
  have : IsIso ((Q).map post ≫ evaluatedEnrichedHom f x₀ y h₁) := ht.symm ▸ inferInstance
  let : IsIso (evaluatedEnrichedHom f x₀ y h₁) := IsIso.of_isIso_comp_left ((Q).map post) _
  let : IsIso (evaluatedGeometricHom f x₀ y h₁) := by
    unfold evaluatedGeometricHom
    infer_instance
  have hs : evaluatedGeometricHom f x y h ≫ preT =
      (Q).map pre ≫ evaluatedGeometricHom f x₀ y h₁ :=
    ForwardHomTriangle.evaluatedPrecompose f source hxx hxy₁ hxy h h₁
  have : IsIso (evaluatedGeometricHom f x y h ≫ preT) := hs.symm ▸ inferInstance
  have : IsIso (evaluatedGeometricHom f x y h) := IsIso.of_isIso_comp_right _ preT
  unfold evaluatedGeometricHom at this
  exact (isIso_comp_right_iff (evaluatedEnrichedHom f x y h) (rightMappingSpaceHomotopyIso _ _).hom).1 this

/-- A point in a locally Kan enriched category gives an equivalence edge
when its two native precomposition tests are geometric weak equivalences. -/
theorem coherentNerveEdge_invStruct_of_nativePrecompose {A : SmallSimplicialCategory.{u}}
    [((N).obj A).Quasicategory]
    (hKan : ∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex)
    {x y : (N).obj A _⦋0⦌} (e : Edge x y)
    (hx : simplicialGeometricWeakEquivalences (nativePrecompose (coherentNerveEdgePoint e) (nv A x)))
    (hy : simplicialGeometricWeakEquivalences (nativePrecompose (coherentNerveEdgePoint e) (nv A y))) :
    Nonempty e.InvStruct := by
  let X := (N).obj A
  let idX : X ⟶ X := 𝟙 X
  have hf a b : IsIso (coherentNerveRightMappingToHom (C := A) a b) := by
    let := hKan (nv A a) (nv A b)
    exact isIso_coherentNerveRightMappingToHom _ _
  have idComp a b : IsIso (evaluatedGeometricHom idX a b (hf a b)) := by
    have idHom : simplicialGeometricWeakEquivalences
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap idX a b) := by
      rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_id]
      exact simplicialGeometricWeakEquivalences.of_isIso _
    have := isIso_evaluatedEnrichedHom idX a b (hf a b) idHom
    unfold evaluatedGeometricHom
    infer_instance
  have ht z (hz : simplicialGeometricWeakEquivalences
      (nativePrecompose (coherentNerveEdgePoint e) (nv A z))) :
      IsIso (homotopyHomPrecompose (pt e) (gv X z)) := by
    let m := (Q).map (nativePrecompose (coherentNerveEdgePoint e) (nv A z))
    let : IsIso m := Localization.inverts (Q) _ _ hz
    let := idComp x z
    let := idComp y z
    have hsq := evaluatedGeometricHom_precompose idX e z (hf x z) (hf y z)
    have hcomp : IsIso (evaluatedGeometricHom idX y z (hf y z) ≫
        homotopyHomPrecompose (pt (e.map idX)) (gv X (idX.app _ z))) := by
      rw [hsq]
      exact inferInstanceAs (IsIso (m ≫ evaluatedGeometricHom idX x z (hf x z)))
    have hh := (isIso_comp_left_iff _ _).1 hcomp
    exact hh
  let hx' : IsIso (eHomWhiskerRight H (eEdge e) (eVertex X x)) := ht x hx
  let hy' : IsIso (eHomWhiskerRight H (eEdge e) (eVertex X y)) := ht y hy
  exact (isIso_homMk_iff_nonempty_invStruct e).1
    ((isIso_eEdge_iff e).1 (isIso_of_preHom (eEdge e)))

end

end HigherToposTheory
