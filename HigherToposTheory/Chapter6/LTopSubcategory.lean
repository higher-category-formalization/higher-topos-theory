module

public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter3.CatInfinityTriangles
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.SmallLimitReduction
import all HigherToposTheory.Chapter2.HomotopySubcategories
import all HigherToposTheory.Chapter2.NCategories
import all HigherToposTheory.Chapter3.CatInfinity

/-!
# The ∞-category `LTop` of ∞-topoi

[HTT Definition 6.3.1.5(1)–(2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=619)
defines `LTop ⊆ Cat̂∞` as the subcategory whose objects are ∞-topoi and whose morphisms
preserve small colimits and finite limits.

This module constructs `LTop` as a homotopy subcategory of `largeCatInfinity.{u}`, proves
that `LTop` is a quasicategory, characterizes its vertices and edges, and specializes the
edge-detection limit criterion of `HigherToposTheory.Chapter6.SmallLimitReduction` to `LTop`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The identity functor preserves `u`-small colimits. -/
theorem preservesSmallColimits_id (C : SSet.{v}) :
    PresheafAmbient.PreservesSmallColimits.{u} (𝟙 C) := by
  intro K _ q hq
  rw [Category.comp_id]
  exact hq

/-- A composite of `u`-small-colimit-preserving functors preserves `u`-small colimits. -/
theorem preservesSmallColimits_comp {B C D : SSet.{v}} {f : B ⟶ C} {g : C ⟶ D}
    (hf : PresheafAmbient.PreservesSmallColimits.{u} f)
    (hg : PresheafAmbient.PreservesSmallColimits.{u} g) :
    PresheafAmbient.PreservesSmallColimits.{u} (f ≫ g) := by
  intro K _ q hq
  rw [← Category.assoc]
  exact hg (q ≫ f) (hf q hq)

/-- Homotopic functors preserve `u`-small colimits together. -/
theorem preservesSmallColimits_iff_of_areHomotopic {C D : SSet.{v}} [D.Quasicategory]
    {f g : C ⟶ D} (h : AreHomotopic f g) :
    PresheafAmbient.PreservesSmallColimits.{u} f ↔
      PresheafAmbient.PreservesSmallColimits.{u} g :=
  forall₃_congr fun _ _ q ↦
    ⟨fun hq hCol ↦ (isColimitDiagram_comp_iff_of_areHomotopic h q).1 (hq hCol),
     fun hq hCol ↦ (isColimitDiagram_comp_iff_of_areHomotopic h q).2 (hq hCol)⟩

/-- The morphism condition of HTT Definition 6.3.1.5(2): a functor between ∞-topoi in
`SSet.{u + 1}` preserves `u`-small colimits and finite limits. -/
def IsLTopMorphism {X Y : SSet.{u + 1}} (f : X ⟶ Y) : Prop :=
  PresheafAmbient.PreservesSmallColimits.{u} f ∧ PreservesFiniteLimits f

theorem isLTopMorphism_id (X : SSet.{u + 1}) : IsLTopMorphism.{u} (𝟙 X) :=
  ⟨preservesSmallColimits_id X, preservesFiniteLimits_id X⟩

theorem IsLTopMorphism.comp {X Y Z : SSet.{u + 1}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsLTopMorphism.{u} f) (hg : IsLTopMorphism.{u} g) : IsLTopMorphism.{u} (f ≫ g) :=
  ⟨preservesSmallColimits_comp hf.1 hg.1, hf.2.comp hg.2⟩

theorem isLTopMorphism_iff_of_areHomotopic {X Y : SSet.{u + 1}} [Y.Quasicategory]
    {f g : X ⟶ Y} (h : AreHomotopic f g) :
    IsLTopMorphism.{u} f ↔ IsLTopMorphism.{u} g :=
  and_congr (preservesSmallColimits_iff_of_areHomotopic h)
    (preservesFiniteLimits_iff_of_areHomotopic h)

private theorem catInfinity_edgeEquiv_symm_id (D : SmallQuasicategory.{u}) :
    ((catInfinity.edgeEquiv D D).symm (𝟙 D.1)).val =
      SSet.const (catInfinity.vertexEquiv.symm D) := by
  let v : catInfinity.{u} _⦋0⦌ := catInfinity.vertexEquiv.symm D
  have hv : catInfinity.vertexEquiv v = D := catInfinity.vertexEquiv.apply_symm_apply D
  let eConst : CoherentNerveEdge (show catInfinitySimplicial.{u} from D) D :=
    ⟨SSet.const v, by
      have h1 : (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
          SSet.const v = SSet.const v := SSet.comp_const _ v
      exact (congrArg (fun k ↦ catInfinity.vertexEquiv (SSet.yonedaEquiv k)) h1).trans
        ((congrArg catInfinity.vertexEquiv (SSet.yonedaEquiv_const v)).trans hv),
      by
      have h0 : (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
          SSet.const v = SSet.const v := SSet.comp_const _ v
      exact (congrArg (fun k ↦ catInfinity.vertexEquiv (SSet.yonedaEquiv k)) h0).trans
        ((congrArg catInfinity.vertexEquiv (SSet.yonedaEquiv_const v)).trans hv)⟩
  suffices h : catInfinity.edgeEquiv D D eConst = 𝟙 D.1 by
    exact congrArg Subtype.val ((Equiv.symm_apply_eq _).2 h.symm)
  apply (catInfinity.homVertexEquiv D D).symm.injective
  rw [catInfinity.edgeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  apply (SSet.unitHomEquiv _).symm.injective
  rw [coherentNerveEdgeEquiv_apply, Equiv.symm_apply_apply]
  have hRHS : (SSet.unitHomEquiv _).symm ((catInfinity.homVertexEquiv D D).symm (𝟙 D.1)) =
      catInfinity.homPointEquiv D D (𝟙 D.1) := by
    simp [catInfinity.homVertexEquiv]
  rw [hRHS, catInfinity.homPointEquiv_id]
  let σ0 : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
  have hConst : (SSet.const v : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}) =
      stdSimplex.map σ0 ≫ SSet.yonedaEquiv.symm v := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    have hL : SSet.yonedaEquiv (SSet.const v : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}) =
        (catInfinity.{u}).map σ0.op v := rfl
    have hR : (SSet.yonedaEquiv.symm v).app (op ⦋1⦌) (SSet.yonedaEquiv (stdSimplex.map σ0)) =
        (catInfinity.{u}).map σ0.op v := by
      have := SSet.yonedaEquiv_naturality σ0 (SSet.yonedaEquiv.symm v)
      rw [Equiv.apply_symm_apply] at this
      exact (SSet.yonedaEquiv_comp _ _).symm.trans this.symm
    exact hL.trans hR.symm
  let F : EnrichedFunctor SSet.{u + 1} (cosimplicialThickening.{u + 1}.obj ⦋1⦌) catInfinitySimplicial.{u} :=
    SSet.yonedaEquiv (SSet.const v : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u})
  let G : EnrichedFunctor SSet.{u + 1} (cosimplicialThickening.{u + 1}.obj ⦋1⦌)
      (cosimplicialThickening.{u + 1}.obj ⦋0⦌) :=
    cosimplicialThickening.{u + 1}.map σ0
  let H : EnrichedFunctor SSet.{u + 1} (cosimplicialThickening.{u + 1}.obj ⦋0⦌) catInfinitySimplicial.{u} :=
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm v)
  have hFGH : F = EnrichedFunctor.comp SSet.{u + 1} G H := by
    change SSet.yonedaEquiv (SSet.const v) = _
    rw [hConst, ← SSet.yonedaEquiv_naturality σ0 (SSet.yonedaEquiv.symm v)]
    rfl
  have hv' : H.obj (SimplicialThickening.mk (ULift.up (0 : Fin 1))) = D := by
    change (SSet.yonedaEquiv (SSet.yonedaEquiv.symm v)).obj _ = D
    rw [Equiv.apply_symm_apply, ← coherentNerveVertexEquiv_eval]
    exact hv
  have hmap := RightMappingComparison.homMap_comp (F := G) (G := H) (H := F) hFGH.symm
    (rfl : G.obj coherentIntervalSource = SimplicialThickening.mk (ULift.up 0))
    (rfl : G.obj coherentIntervalTarget = SimplicialThickening.mk (ULift.up 0))
    hv' hv'
    ((coherentNerveEdge_source eConst.val).symm.trans eConst.property.1)
    ((coherentNerveEdge_target eConst.val).symm.trans eConst.property.2)
  rw [← hmap, ← Category.assoc]
  have hG : coherentIntervalPathIso.{u + 1}.hom ≫
      RightMappingComparison.homMap G rfl rfl =
      eId SSet.{u + 1} (SimplicialThickening.mk (ULift.up (0 : Fin 1))) := by
    let : Subsingleton (SimplicialThickening.Path (G.obj coherentIntervalSource).as
        (G.obj coherentIntervalTarget).as) :=
      SimplicialThickening.Path.subsingleton_of_forall_not_lt fun _ h₀ h₁ ↦
        absurd (lt_trans h₀ h₁) (lt_irrefl _)
    exact SimplicialThickening.hom_ext_of_subsingleton _ _
  rw [hG]
  simp only [RightMappingComparison.homMap]
  rw [← Category.assoc]
  have hIdH : eId SSet.{u + 1} (SimplicialThickening.mk (ULift.up (0 : Fin 1))) ≫
      H.map (SimplicialThickening.mk (ULift.up (0 : Fin 1)))
        (SimplicialThickening.mk (ULift.up (0 : Fin 1))) =
      eId SSet.{u + 1} (H.obj (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) :=
    H.map_id (SimplicialThickening.mk (ULift.up (0 : Fin 1)))
  change (eId SSet.{u + 1} (SimplicialThickening.mk (ULift.up (0 : Fin 1))) ≫
      H.map (SimplicialThickening.mk (ULift.up (0 : Fin 1)))
        (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) ≫ _ = _
  rw [hIdH]
  have hFinal : ∀ (X : catInfinitySimplicial.{u}) (hX : X = D)
      (h : (X ⟶[SSet.{u + 1}] X) = (D ⟶[SSet.{u + 1}] D)),
      eId SSet.{u + 1} X ≫ eqToHom h = eId SSet.{u + 1} D := by
    rintro X rfl h; simp
  exact hFinal _ hv' _

private theorem areHomotopic_of_ulift_funSpace_iso {C D : SmallQuasicategory.{u}}
    {f g : C.1 ⟶ D.1}
    (e : Edge (SSet.unitHomEquiv (catInfinity.funSpace C D)
        (curry' ((SSet.uliftFunctor.{u + 1, u}).map f)))
      (SSet.unitHomEquiv (catInfinity.funSpace C D)
        (curry' ((SSet.uliftFunctor.{u + 1, u}).map g))))
    (he : IsIso (HomotopyCategory.homMk e)) :
    AreHomotopic f g := by
  let : IsIso (simplicialULiftExpComparison.{u, u + 1} C.1 D.1) :=
    isIso_simplicialULiftExpComparison.{u, u + 1} C.1 D.1
  let φ := asIso (simplicialULiftExpComparison.{u, u + 1} C.1 D.1)
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : ((ihom C.1).obj D.1).Quasicategory := quasicategory_ihom C.1 D.1
  let : ((SSet.uliftFunctor.{u + 1, u}).obj ((ihom C.1).obj D.1)).Quasicategory :=
    (quasicategory_ulift_iff ((ihom C.1).obj D.1)).2 inferInstance
  let : (catInfinity.funSpace C D).Quasicategory :=
    quasicategory_ihom (catInfinity.lift C) (catInfinity.lift D)
  let eU := e.map φ.inv
  have heU : IsIso (HomotopyCategory.homMk eU) := by
    have : HomotopyCategory.homMk eU = (mapHomotopyCategory φ.inv).map (HomotopyCategory.homMk e) := rfl
    rw [this]
    infer_instance
  have hUpVert (k : C.1 ⟶ D.1) :
      φ.hom.app (op ⦋0⦌)
        (ULift.up ((functorSimplicialSetVertexEquiv C.1 D.1).symm k) :
          ((SSet.uliftFunctor.{u + 1, u}).obj ((ihom C.1).obj D.1)) _⦋0⦌) =
      SSet.unitHomEquiv (catInfinity.funSpace C D) (curry' ((SSet.uliftFunctor.{u + 1, u}).map k)) := by
    let v0 : ((SSet.uliftFunctor.{u + 1, u}).obj ((ihom C.1).obj D.1)) _⦋0⦌ :=
      ULift.up ((functorSimplicialSetVertexEquiv C.1 D.1).symm k)
    apply (SSet.unitHomEquiv (catInfinity.funSpace C D)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply (ihom.adjunction (catInfinity.lift C)).homEquiv _ _ |>.symm.injective
    change uncurry ((SSet.unitHomEquiv _).symm (φ.hom.app (op ⦋0⦌) v0)) =
      uncurry (curry' ((SSet.uliftFunctor.{u + 1, u}).map k))
    have hUnit : (SSet.unitHomEquiv ((SSet.uliftFunctor.{u + 1, u}).obj ((ihom C.1).obj D.1))).symm v0 =
        Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
          (SSet.uliftFunctor.{u + 1, u}).map (curry' k) := by
      ext d x
      rfl
    have hComp : (SSet.unitHomEquiv (catInfinity.funSpace C D)).symm (φ.hom.app (op ⦋0⦌) v0) =
        (SSet.unitHomEquiv ((SSet.uliftFunctor.{u + 1, u}).obj ((ihom C.1).obj D.1))).symm v0 ≫ φ.hom := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      change φ.hom.app (op ⦋0⦌) v0 =
        φ.hom.app (op ⦋0⦌) (SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm v0))
      rw [Equiv.apply_symm_apply]
    rw [hComp, hUnit, Category.assoc]
    change uncurry (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
      (SSet.uliftFunctor.{u + 1, u}).map (curry' k) ≫ simplicialULiftExpComparison.{u, u + 1} C.1 D.1) = _
    rw [uncurry_natural_left, simplicialULiftExpComparison, uncurry_natural_left, uncurry_curry,
      Functor.LaxMonoidal.μ_natural_right_assoc, ← CategoryTheory.Functor.map_comp,
      ← uncurry_eq, curry', uncurry_curry, curry', uncurry_curry, CategoryTheory.Functor.map_comp,
      ← Category.assoc, ← Category.assoc, Category.assoc (SSet.uliftFunctor.obj C.1 ◁ _),
      ← Functor.LaxMonoidal.right_unitality]
  have hDownVert (k : C.1 ⟶ D.1) :
      ULift.down (φ.inv.app (op ⦋0⦌) (SSet.unitHomEquiv (catInfinity.funSpace C D)
        (curry' ((SSet.uliftFunctor.{u + 1, u}).map k)))) =
      (functorSimplicialSetVertexEquiv C.1 D.1).symm k := by
    let v0 : ((SSet.uliftFunctor.{u + 1, u}).obj ((ihom C.1).obj D.1)) _⦋0⦌ :=
      ULift.up ((functorSimplicialSetVertexEquiv C.1 D.1).symm k)
    rw [← hUpVert k]
    have hEq := ConcreteCategory.congr_hom (congr_app φ.hom_inv_id (op ⦋0⦌)) v0
    exact congrArg ULift.down hEq
  let eDown : Edge ((functorSimplicialSetVertexEquiv C.1 D.1).symm f)
      ((functorSimplicialSetVertexEquiv C.1 D.1).symm g) :=
    Edge.mk (ULift.down eU.edge)
      ((congrArg ULift.down eU.src_eq).trans (hDownVert f))
      ((congrArg ULift.down eU.tgt_eq).trans (hDownVert g))
  have hInv : Nonempty eU.InvStruct := (isIso_homMk_iff_nonempty_invStruct eU).1 heU
  rcases hInv with ⟨I⟩
  have hInvDown : Nonempty eDown.InvStruct :=
    ⟨⟨Edge.mk (ULift.down I.inv.edge)
        ((congrArg ULift.down I.inv.src_eq).trans (hDownVert g))
        ((congrArg ULift.down I.inv.tgt_eq).trans (hDownVert f)),
      Edge.CompStruct.mk (ULift.down I.homInvId.simplex)
        (congrArg ULift.down I.homInvId.d₂)
        (congrArg ULift.down I.homInvId.d₀)
        ((congrArg ULift.down I.homInvId.d₁).trans
          (congrArg (fun x ↦ (Edge.id x).edge) (hDownVert f))),
      Edge.CompStruct.mk (ULift.down I.invHomId.simplex)
        (congrArg ULift.down I.invHomId.d₂)
        (congrArg ULift.down I.invHomId.d₀)
        ((congrArg ULift.down I.invHomId.d₁).trans
          (congrArg (fun x ↦ (Edge.id x).edge) (hDownVert g)))⟩⟩
  let : (functorSimplicialSet C.1 D.1).Quasicategory := quasicategory_ihom C.1 D.1
  have : IsIso (HomotopyCategory.homMk eDown) :=
    (isIso_homMk_iff_nonempty_invStruct eDown).2 hInvDown
  exact ⟨asIso (HomotopyCategory.homMk eDown)⟩

private theorem edge_id_eq_yonedaEquiv_const {X : SSet.{v}} (x : X _⦋0⦌) :
    (Edge.id x).edge = SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{v}) ⟶ X) := by
  have h : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
    ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  change X.map (SimplexCategory.σ (0 : Fin 1)).op x = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x
  rw [h]

private theorem delta_yonedaEquiv {C : SSet.{v}} {n : ℕ} (i : Fin (n + 2))
    (f : (Δ[n + 1] : SSet.{v}) ⟶ C) :
    C.δ i (SSet.yonedaEquiv f) = SSet.yonedaEquiv (stdSimplex.δ i ≫ f) :=
  SSet.yonedaEquiv_naturality (SimplexCategory.δ i) f

/-- An edge of `catInfinity.{u}` is homotopic to another edge with the same endpoints
whenever they represent the same morphism in the homotopy category of `catInfinity.{u}`. -/
theorem areHomotopic_of_catInfinity_homMk_eq {C D : SmallQuasicategory.{u}}
    {e₁ e₂ : CoherentNerveEdge (show catInfinitySimplicial.{u} from C) D}
    (h : HomotopyCategory.homMk (show Edge (catInfinity.vertexEquiv.symm C)
          (catInfinity.vertexEquiv.symm D) from
        Edge.mk (SSet.yonedaEquiv e₁.val)
          (catInfinity.vertexEquiv.injective (by
            rw [Equiv.apply_symm_apply, delta_yonedaEquiv]; exact e₁.property.1))
          (catInfinity.vertexEquiv.injective (by
            rw [Equiv.apply_symm_apply, delta_yonedaEquiv]; exact e₁.property.2))) =
      HomotopyCategory.homMk (show Edge (catInfinity.vertexEquiv.symm C)
          (catInfinity.vertexEquiv.symm D) from
        Edge.mk (SSet.yonedaEquiv e₂.val)
          (catInfinity.vertexEquiv.injective (by
            rw [Equiv.apply_symm_apply, delta_yonedaEquiv]; exact e₂.property.1))
          (catInfinity.vertexEquiv.injective (by
            rw [Equiv.apply_symm_apply, delta_yonedaEquiv]; exact e₂.property.2)))) :
    AreHomotopic (catInfinity.edgeEquiv C D e₁) (catInfinity.edgeEquiv C D e₂) := by
  let f₁ := catInfinity.edgeEquiv C D e₁
  let f₂ := catInfinity.edgeEquiv C D e₂
  let cmp : (catInfinity.{u}).HomotopyCategory ⥤ ((truncation 2).obj (catInfinity.{u})).HomotopyCategory₂ :=
    Truncated.HomotopyCategory.lift Truncated.HomotopyCategory₂.mk
      (fun e ↦ Truncated.HomotopyCategory₂.homMk e)
      (fun _ ↦ Truncated.HomotopyCategory₂.homMk_id _)
      (fun h ↦ h.homotopyCategory₂_fac)
  have hmaps {x y : (catInfinity.{u}) _⦋0⦌} (p : Edge x y) :
      cmp.map (HomotopyCategory.homMk p) = Truncated.HomotopyCategory₂.homMk p.toTruncated :=
    Truncated.HomotopyCategory.lift_map_homMk _ _ _ (fun h ↦ h.homotopyCategory₂_fac) p.toTruncated
  obtain ⟨t⟩ := Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicL.mp
    ((hmaps _).symm.trans ((congrArg cmp.map h).trans (hmaps _)))
  let σComp := Edge.CompStruct.ofTruncated t
  let b : (∂Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u} :=
    (boundary 2).ι ≫ SSet.yonedaEquiv.symm σComp.simplex
  have hf : boundary.ι 2 ≫ b = ((catInfinity.edgeEquiv C D).symm f₁).val := by
    dsimp only [b, f₁]
    rw [Equiv.symm_apply_apply]
    apply SSet.yonedaEquiv.injective
    rw [← Category.assoc, show boundary.ι (2 : Fin 3) ≫ (boundary 2).ι = stdSimplex.δ 2 from rfl,
      ← delta_yonedaEquiv, Equiv.apply_symm_apply]
    exact σComp.d₂
  have hg : boundary.ι 0 ≫ b = ((catInfinity.edgeEquiv D D).symm (𝟙 D.1)).val := by
    dsimp only [b]
    rw [catInfinity_edgeEquiv_symm_id]
    apply SSet.yonedaEquiv.injective
    rw [← Category.assoc, show boundary.ι (0 : Fin 3) ≫ (boundary 2).ι = stdSimplex.δ 0 from rfl,
      ← delta_yonedaEquiv, Equiv.apply_symm_apply, σComp.d₀]
    exact edge_id_eq_yonedaEquiv_const (catInfinity.vertexEquiv.symm D)
  have hh : boundary.ι 1 ≫ b = ((catInfinity.edgeEquiv C D).symm f₂).val := by
    dsimp only [b, f₂]
    rw [Equiv.symm_apply_apply]
    apply SSet.yonedaEquiv.injective
    rw [← Category.assoc, show boundary.ι (1 : Fin 3) ≫ (boundary 2).ι = stdSimplex.δ 1 from rfl,
      ← delta_yonedaEquiv, Equiv.apply_symm_apply]
    exact σComp.d₁
  obtain ⟨eFun, heIso⟩ := (catInfinity.exists_twoSimplex_iff b hf hg hh).1
    ⟨SSet.yonedaEquiv.symm σComp.simplex, rfl⟩
  have hHom := areHomotopic_of_ulift_funSpace_iso eFun heIso
  rw [Category.comp_id] at hHom
  exact hHom.symm

/-- Extract the underlying functor `C.1 ⟶ D.1` of a 1-simplex in `catInfinity.{u}`. -/
def catInfinityEdgeFunctor (e : (catInfinity.{u}) _⦋1⦌) :
    (catInfinity.vertexEquiv ((catInfinity.{u}).δ (1 : Fin 2) e)).1 ⟶
      (catInfinity.vertexEquiv ((catInfinity.{u}).δ (0 : Fin 2) e)).1 :=
  catInfinity.edgeEquiv _ _ ⟨SSet.yonedaEquiv.symm e, by
    constructor
    · exact congrArg catInfinity.vertexEquiv
        ((SSet.yonedaEquiv_naturality (SimplexCategory.δ (1 : Fin 2)) (SSet.yonedaEquiv.symm e)).symm.trans
          (congrArg ((catInfinity.{u}).δ (1 : Fin 2)) (Equiv.apply_symm_apply _ _)))
    · exact congrArg catInfinity.vertexEquiv
        ((SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 2)) (SSet.yonedaEquiv.symm e)).symm.trans
          (congrArg ((catInfinity.{u}).δ (0 : Fin 2)) (Equiv.apply_symm_apply _ _)))⟩

/-- The composite functor of a 2-simplex in `catInfinity.{u}` is homotopic to its long edge. -/
theorem areHomotopic_catInfinity_twoSimplex {C₀ C₁ C₂ : SmallQuasicategory.{u}}
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1}
    (σ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u})
    (hf : stdSimplex.δ (2 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₀ C₁).symm f).val)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₁ C₂).symm g).val)
    (hh : stdSimplex.δ (1 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₀ C₂).symm h).val) :
    AreHomotopic h (f ≫ g) := by
  let b : (∂Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u} := (boundary 2).ι ≫ σ
  have hf' : boundary.ι 2 ≫ b = ((catInfinity.edgeEquiv C₀ C₁).symm f).val := by
    dsimp only [b]; rw [← Category.assoc]; exact hf
  have hg' : boundary.ι 0 ≫ b = ((catInfinity.edgeEquiv C₁ C₂).symm g).val := by
    dsimp only [b]; rw [← Category.assoc]; exact hg
  have hh' : boundary.ι 1 ≫ b = ((catInfinity.edgeEquiv C₀ C₂).symm h).val := by
    dsimp only [b]; rw [← Category.assoc]; exact hh
  obtain ⟨eFun, heIso⟩ := (catInfinity.exists_twoSimplex_iff b hf' hg' hh').1 ⟨σ, rfl⟩
  exact areHomotopic_of_ulift_funSpace_iso eFun heIso

/-- Objects of the ordinary homotopy category `h(LTop)`: vertices of `largeCatInfinity.{u}`
whose underlying quasicategory is an ∞-topos. -/
structure LTopHObj : Type (u + 2) where
  obj : (largeCatInfinity.{u}).HomotopyCategory
  isTopos : IsInfinityTopos.{u, u + 1}
    (catInfinity.vertexEquiv (SSet.HomotopyCategory.objEquiv obj)).1

/-- View an edge of `largeCatInfinity.{u}` as a coherent nerve edge between its endpoint
quasicategories. -/
def coherentEdgeOfEdge {x y : (largeCatInfinity.{u}) _⦋0⦌} (e : Edge x y) :
    CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from catInfinity.vertexEquiv x)
      (catInfinity.vertexEquiv y) :=
  ⟨SSet.yonedaEquiv.symm e.edge, by
    constructor
    · change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
        SSet.yonedaEquiv.symm e.edge)) = catInfinity.vertexEquiv x
      rw [← delta_yonedaEquiv, Equiv.apply_symm_apply, e.src_eq]
    · change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
        SSet.yonedaEquiv.symm e.edge)) = catInfinity.vertexEquiv y
      rw [← delta_yonedaEquiv, Equiv.apply_symm_apply, e.tgt_eq]⟩

/-- A morphism in `(largeCatInfinity.{u}).HomotopyCategory` belongs to `LTop` when its
representing functor preserves `u`-small colimits and finite limits. -/
def IsLTopHomotopyHom {X Y : (largeCatInfinity.{u}).HomotopyCategory} (φ : X ⟶ Y) : Prop :=
  ∀ e : Edge (SSet.HomotopyCategory.objEquiv X) (SSet.HomotopyCategory.objEquiv Y),
    HomotopyCategory.homMk e = φ →
    IsLTopMorphism.{u} (catInfinity.edgeEquiv _ _ (coherentEdgeOfEdge e))

theorem isLTopHomotopyHom_iff_exists {X Y : (largeCatInfinity.{u}).HomotopyCategory} (φ : X ⟶ Y) :
    IsLTopHomotopyHom.{u} φ ↔
      ∃ e : Edge (SSet.HomotopyCategory.objEquiv X) (SSet.HomotopyCategory.objEquiv Y),
        HomotopyCategory.homMk e = φ ∧
        IsLTopMorphism.{u} (catInfinity.edgeEquiv _ _ (coherentEdgeOfEdge e)) := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom φ
    exact ⟨e, he, h e he⟩
  · rintro ⟨e₀, he₀, hm₀⟩ e he
    have hHom := areHomotopic_of_catInfinity_homMk_eq
      (e₁ := coherentEdgeOfEdge e₀) (e₂ := coherentEdgeOfEdge e)
      (by
        have hEq : ∀ {x y x' y' : (largeCatInfinity.{u}) _⦋0⦌}
            (hx : x' = x) (hy : y' = y) (f₁ f₂ : Edge x y)
            {s₁ s₂ : (largeCatInfinity.{u}) _⦋1⦌} (hs₁ : s₁ = f₁.edge) (hs₂ : s₂ = f₂.edge)
            (hsrc₁ : (largeCatInfinity.{u}).δ 1 s₁ = x') (htgt₁ : (largeCatInfinity.{u}).δ 0 s₁ = y')
            (hsrc₂ : (largeCatInfinity.{u}).δ 1 s₂ = x') (htgt₂ : (largeCatInfinity.{u}).δ 0 s₂ = y'),
            HomotopyCategory.homMk f₁ = HomotopyCategory.homMk f₂ →
            HomotopyCategory.homMk (show Edge x' y' from Edge.mk s₁ hsrc₁ htgt₁) =
              HomotopyCategory.homMk (show Edge x' y' from Edge.mk s₂ hsrc₂ htgt₂) := by
          rintro x y x' y' rfl rfl f₁ f₂ s₁ s₂ rfl rfl hsrc₁ htgt₁ hsrc₂ htgt₂ h12
          exact h12
        exact hEq (catInfinity.vertexEquiv.symm_apply_apply _)
          (catInfinity.vertexEquiv.symm_apply_apply _) e₀ e
          (Equiv.apply_symm_apply SSet.yonedaEquiv e₀.edge)
          (Equiv.apply_symm_apply SSet.yonedaEquiv e.edge) _ _ _ _ (he₀.trans he.symm))
    let : (catInfinity.vertexEquiv (SSet.HomotopyCategory.objEquiv Y)).1.Quasicategory :=
      (catInfinity.vertexEquiv (SSet.HomotopyCategory.objEquiv Y)).2
    exact (isLTopMorphism_iff_of_areHomotopic hHom).1 hm₀

theorem isLTopHomotopyHom_id (X : (largeCatInfinity.{u}).HomotopyCategory) :
    IsLTopHomotopyHom.{u} (𝟙 X) := by
  rw [isLTopHomotopyHom_iff_exists]
  let C := catInfinity.vertexEquiv (SSet.HomotopyCategory.objEquiv X)
  let e : Edge (SSet.HomotopyCategory.objEquiv X) (SSet.HomotopyCategory.objEquiv X) :=
    Edge.id (SSet.HomotopyCategory.objEquiv X)
  refine ⟨e, HomotopyCategory.homMk_id _, ?_⟩
  have hConst : (coherentEdgeOfEdge e).val = SSet.const (catInfinity.vertexEquiv.symm C) := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge) = _
    rw [Equiv.apply_symm_apply]
    have hx : catInfinity.vertexEquiv.symm C = SSet.HomotopyCategory.objEquiv X :=
      catInfinity.vertexEquiv.symm_apply_apply _
    rw [hx]
    exact edge_id_eq_yonedaEquiv_const (SSet.HomotopyCategory.objEquiv X)
  have hId : catInfinity.edgeEquiv C C (coherentEdgeOfEdge e) = 𝟙 C.1 := by
    apply (catInfinity.edgeEquiv C C).symm.injective
    apply Subtype.ext
    rw [Equiv.symm_apply_apply]
    exact hConst.trans (catInfinity_edgeEquiv_symm_id C).symm
  rw [hId]
  exact isLTopMorphism_id C.1

theorem IsLTopHomotopyHom.comp {X Y Z : (largeCatInfinity.{u}).HomotopyCategory}
    {φ : X ⟶ Y} {ψ : Y ⟶ Z}
    (hφ : IsLTopHomotopyHom.{u} φ) (hψ : IsLTopHomotopyHom.{u} ψ) :
    IsLTopHomotopyHom.{u} (φ ≫ ψ) := by
  obtain ⟨e₁, he₁, hf₁⟩ := (isLTopHomotopyHom_iff_exists φ).1 hφ
  obtain ⟨e₂, he₂, hf₂⟩ := (isLTopHomotopyHom_iff_exists ψ).1 hψ
  let C₀ := catInfinity.vertexEquiv (SSet.HomotopyCategory.objEquiv X)
  let C₁ := catInfinity.vertexEquiv (SSet.HomotopyCategory.objEquiv Y)
  let C₂ := catInfinity.vertexEquiv (SSet.HomotopyCategory.objEquiv Z)
  let e₃ := e₁.comp e₂
  let comp := e₁.compStruct e₂
  have he₃ : HomotopyCategory.homMk e₃ = φ ≫ ψ := by
    rw [← he₁, ← he₂]
    exact (HomotopyCategory.homMk_comp_homMk comp).symm
  rw [isLTopHomotopyHom_iff_exists]
  refine ⟨e₃, he₃, ?_⟩
  let f := catInfinity.edgeEquiv C₀ C₁ (coherentEdgeOfEdge e₁)
  let g := catInfinity.edgeEquiv C₁ C₂ (coherentEdgeOfEdge e₂)
  let h := catInfinity.edgeEquiv C₀ C₂ (coherentEdgeOfEdge e₃)
  have hHom : AreHomotopic h (f ≫ g) :=
    areHomotopic_catInfinity_twoSimplex (SSet.yonedaEquiv.symm comp.simplex)
      (by
        dsimp only [f]; rw [Equiv.symm_apply_apply]
        apply SSet.yonedaEquiv.injective
        rw [← delta_yonedaEquiv, Equiv.apply_symm_apply]
        change (largeCatInfinity.{u}).δ (2 : Fin 3) comp.simplex = SSet.yonedaEquiv (SSet.yonedaEquiv.symm e₁.edge)
        rw [Equiv.apply_symm_apply]; exact comp.d₂)
      (by
        dsimp only [g]; rw [Equiv.symm_apply_apply]
        apply SSet.yonedaEquiv.injective
        rw [← delta_yonedaEquiv, Equiv.apply_symm_apply]
        change (largeCatInfinity.{u}).δ (0 : Fin 3) comp.simplex = SSet.yonedaEquiv (SSet.yonedaEquiv.symm e₂.edge)
        rw [Equiv.apply_symm_apply]; exact comp.d₀)
      (by
        dsimp only [h]; rw [Equiv.symm_apply_apply]
        apply SSet.yonedaEquiv.injective
        rw [← delta_yonedaEquiv, Equiv.apply_symm_apply]
        change (largeCatInfinity.{u}).δ (1 : Fin 3) comp.simplex = SSet.yonedaEquiv (SSet.yonedaEquiv.symm e₃.edge)
        rw [Equiv.apply_symm_apply]; exact comp.d₁)
  let : C₂.1.Quasicategory := C₂.2
  exact (isLTopMorphism_iff_of_areHomotopic hHom).2 (hf₁.comp hf₂)

/-- The ordinary homotopy category of `LTop` as a subcategory of
`(largeCatInfinity.{u}).HomotopyCategory`. -/
instance : Category.{u + 2} LTopHObj.{u} where
  Hom X Y := { φ : X.obj ⟶ Y.obj // IsLTopHomotopyHom.{u} φ }
  id X := ⟨𝟙 X.obj, isLTopHomotopyHom_id X.obj⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩

/-- The faithful, object-injective inclusion `h(LTop) ⥤ h(Cat̂∞)`. -/
def LTopHInclusion : LTopHObj.{u} ⥤ (largeCatInfinity.{u}).HomotopyCategory where
  obj X := X.obj
  map f := f.1

instance : LTopHInclusion.{u}.Faithful where
  map_injective h := Subtype.ext h

theorem LTopHInclusion_obj_injective : Function.Injective LTopHInclusion.{u}.obj := by
  intro X Y h
  cases X; cases Y
  cases h
  rfl

/-- **HTT Definition 6.3.1.5(1)–(2).** The ∞-category `LTop ⊆ Cat̂∞` of ∞-topoi and functors
preserving small colimits and finite limits, realized as a homotopy subcategory of
`largeCatInfinity.{u}`. -/
def LTop : (largeCatInfinity.{u}).Subcomplex :=
  homotopySubcategory LTopHInclusion.{u}

/-- The inclusion `LTop ⊆ Cat̂∞` is an inner fibration. -/
theorem innerFibration_LTop_ι : InnerFibration LTop.{u}.ι :=
  innerFibration_homotopySubcategory_ι LTopHInclusion.{u} LTopHInclusion_obj_injective.{u}

/-- `LTop` is a quasicategory. -/
instance quasicategory_LTop : (LTop.{u} : SSet.{u + 2}).Quasicategory :=
  quasicategory_homotopySubcategory LTopHInclusion.{u} LTopHInclusion_obj_injective.{u}

/-- `LTop` is determined by its vertices and edges inside `largeCatInfinity.{u}`. -/
theorem isVertexEdgeDetermined_LTop : IsVertexEdgeDetermined LTop.{u} :=
  isVertexEdgeDetermined_homotopySubcategory LTopHInclusion.{u} LTopHInclusion_obj_injective.{u}

/-- A vertex of `largeCatInfinity.{u}` lies in `LTop` iff its underlying quasicategory is an
∞-topos. -/
theorem mem_LTop_vertex_iff (x : (largeCatInfinity.{u}) _⦋0⦌) :
    x ∈ LTop.{u}.obj (op ⦋0⦌) ↔ IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv x).1 := by
  have hUnit : (nerveAdjunction.unit.app largeCatInfinity.{u}).app (op ⦋0⦌) x =
      ComposableArrows.mk₀ (SSet.HomotopyCategory.mk x) := by
    refine ComposableArrows.ext₀ ?_
    exact (nerveAdjunction_unit_obj x 0).trans (congrArg SSet.HomotopyCategory.mk
      (by
        have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
          ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
        change (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
        rw [h, op_id, CategoryTheory.Functor.map_id]; rfl))
  constructor
  · rintro ⟨r, hr⟩
    have hEq : r ⋙ LTopHInclusion.{u} = ComposableArrows.mk₀ (SSet.HomotopyCategory.mk x) :=
      hr.trans hUnit
    have h0 : (r.obj 0).obj = SSet.HomotopyCategory.mk x :=
      congrArg (fun t : ComposableArrows (largeCatInfinity.{u}).HomotopyCategory 0 ↦ t.obj 0) hEq
    have hObj : SSet.HomotopyCategory.objEquiv (r.obj 0).obj = x := by
      rw [h0]; rfl
    exact hObj ▸ (r.obj 0).isTopos
  · intro hx
    let X : LTopHObj.{u} := ⟨SSet.HomotopyCategory.mk x, hx⟩
    refine ⟨ComposableArrows.mk₀ X, ?_⟩
    exact (ComposableArrows.ext₀ rfl).trans hUnit.symm

/-- An edge of `largeCatInfinity.{u}` lies in `LTop` iff its endpoints are ∞-topoi and its
underlying functor preserves `u`-small colimits and finite limits. -/
theorem mem_LTop_edge_iff (e : (largeCatInfinity.{u}) _⦋1⦌) :
    e ∈ LTop.{u}.obj (op ⦋1⦌) ↔
      IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).1 ∧
      IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).1 ∧
      IsLTopMorphism.{u} (catInfinityEdgeFunctor e) := by
  constructor
  · rintro ⟨r, hr⟩
    have hEq : r ⋙ LTopHInclusion.{u} = ComposableArrows.mk₁ (HomotopyCategory.homMk (Edge.mk' e)) :=
      hr.trans (nerveAdjunction_unit_edge (S := largeCatInfinity.{u}) e)
    have h0 : (r.obj 0).obj = SSet.HomotopyCategory.mk ((largeCatInfinity.{u}).δ (1 : Fin 2) e) :=
      congrArg (fun t : ComposableArrows (largeCatInfinity.{u}).HomotopyCategory 1 ↦ t.obj 0) hEq
    have h1 : (r.obj 1).obj = SSet.HomotopyCategory.mk ((largeCatInfinity.{u}).δ (0 : Fin 2) e) :=
      congrArg (fun t : ComposableArrows (largeCatInfinity.{u}).HomotopyCategory 1 ↦ t.obj 1) hEq
    have hx0 : SSet.HomotopyCategory.objEquiv (r.obj 0).obj = (largeCatInfinity.{u}).δ (1 : Fin 2) e := by
      rw [h0]; rfl
    have hx1 : SSet.HomotopyCategory.objEquiv (r.obj 1).obj = (largeCatInfinity.{u}).δ (0 : Fin 2) e := by
      rw [h1]; rfl
    refine ⟨hx0 ▸ (r.obj 0).isTopos, hx1 ▸ (r.obj 1).isTopos, ?_⟩
    let φ : (r.obj 0).obj ⟶ (r.obj 1).obj := (r.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).1
    have hφ : IsLTopHomotopyHom.{u} φ := (r.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).2
    have hArr : eqToHom h0.symm ≫ φ ≫ eqToHom h1 = HomotopyCategory.homMk (Edge.mk' e) :=
      functor_congr_hom_of_eq hEq (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    let e' : Edge (SSet.HomotopyCategory.objEquiv (r.obj 0).obj)
        (SSet.HomotopyCategory.objEquiv (r.obj 1).obj) :=
      Edge.mk e hx0.symm hx1.symm
    have he' : HomotopyCategory.homMk e' = φ := by
      have hEdgeEq : HomotopyCategory.homMk e' =
          eqToHom h0 ≫ HomotopyCategory.homMk (Edge.mk' e) ≫ eqToHom h1.symm := by
        have hTransport : ∀ {A B : (largeCatInfinity.{u}).HomotopyCategory}
            (hA : A = SSet.HomotopyCategory.mk ((largeCatInfinity.{u}).δ (1 : Fin 2) e))
            (hB : B = SSet.HomotopyCategory.mk ((largeCatInfinity.{u}).δ (0 : Fin 2) e)),
            HomotopyCategory.homMk (Edge.mk e
              (by rw [hA]; rfl) (by rw [hB]; rfl)) =
              eqToHom hA ≫ HomotopyCategory.homMk (Edge.mk' e) ≫ eqToHom hB.symm := by
          intro A B hA hB
          cases hA; cases hB; simp [Edge.mk']
        exact hTransport h0 h1
      rw [hEdgeEq, ← hArr]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]
    have hM := hφ e' he'
    have hEqF : ∀ (x₀ x₁ : (largeCatInfinity.{u}) _⦋0⦌)
        (hx0' : x₀ = (largeCatInfinity.{u}).δ (1 : Fin 2) e)
        (hx1' : x₁ = (largeCatInfinity.{u}).δ (0 : Fin 2) e),
        IsLTopMorphism.{u} (catInfinity.edgeEquiv _ _ (coherentEdgeOfEdge (Edge.mk e hx0'.symm hx1'.symm))) →
        IsLTopMorphism.{u} (catInfinityEdgeFunctor e) := by
      intro x₀ x₁ hx0' hx1' h
      cases hx0'; cases hx1'
      exact h
    exact hEqF _ _ hx0 hx1 hM
  · rintro ⟨h0, h1, hm⟩
    let X : LTopHObj.{u} := ⟨SSet.HomotopyCategory.mk ((largeCatInfinity.{u}).δ (1 : Fin 2) e), h0⟩
    let Y : LTopHObj.{u} := ⟨SSet.HomotopyCategory.mk ((largeCatInfinity.{u}).δ (0 : Fin 2) e), h1⟩
    have hφ : IsLTopHomotopyHom.{u} (HomotopyCategory.homMk (Edge.mk' e)) :=
      (isLTopHomotopyHom_iff_exists _).2 ⟨Edge.mk' e, rfl, hm⟩
    let r : (nerve LTopHObj.{u}) _⦋1⦌ :=
      ComposableArrows.mk₁ (⟨HomotopyCategory.homMk (Edge.mk' e), hφ⟩ : X ⟶ Y)
    refine ⟨r, ?_⟩
    exact (nerveMap_app_mk₁ LTopHInclusion.{u} _).trans
      (nerveAdjunction_unit_edge (S := largeCatInfinity.{u}) e).symm

private theorem isLTopMorphism_of_eqToHom_right {X Y Y' : SSet.{u + 1}} (hY : Y = Y')
    {f : X ⟶ Y} (hf : IsLTopMorphism.{u} (f ≫ eqToHom hY)) : IsLTopMorphism.{u} f := by
  cases hY
  simpa using hf

private theorem isLTopMorphism_of_eqToHom_both {X X' Y Y' : SSet.{u + 1}}
    (hX : X' = X) (hY : Y = Y') {f : X ⟶ Y} (hf : IsLTopMorphism.{u} f) :
    IsLTopMorphism.{u} (eqToHom hX ≫ f ≫ eqToHom hY) := by
  cases hX; cases hY
  simpa using hf

private theorem catInfinity_edgeEquiv_symm_eqToHom {C₀ C₁ C₀' C₁' : SmallQuasicategory.{u}}
    (h0 : C₀' = C₀) (h1 : C₁ = C₁') (e : (catInfinity.{u}) _⦋1⦌)
    (he0 : catInfinity.vertexEquiv ((catInfinity.{u}).δ (1 : Fin 2) e) = C₀')
    (he1 : catInfinity.vertexEquiv ((catInfinity.{u}).δ (0 : Fin 2) e) = C₁') :
    ((catInfinity.edgeEquiv C₀' C₁').symm
      (eqToHom (congrArg Subtype.val h0) ≫
        eqToHom (congrArg Subtype.val (he0.trans h0).symm) ≫
        catInfinityEdgeFunctor e ≫
        eqToHom (congrArg Subtype.val (he1.trans h1.symm)) ≫
        eqToHom (congrArg Subtype.val h1))).val = SSet.yonedaEquiv.symm e := by
  cases h0; cases h1; cases he0; cases he1
  dsimp only [catInfinityEdgeFunctor]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Equiv.symm_apply_apply]

/-- **Limit Detection in `LTop`.** A left cone `q : Δ⁰ ⋆ K ⟶ LTop` whose underlying cone in
`largeCatInfinity.{u}` is a limit diagram is already a limit diagram in `LTop`, provided that
for every ∞-topos `Z` and functor `f : Z ⟶ apex(q)` such that `f ≫ π_k` preserves small
colimits and finite limits for every `k ∈ K`, `f` itself preserves small colimits and finite
limits. -/
theorem isLimitDiagram_LTop_of_detection {K : SSet.{u + 2}} (q : simplicialLeftCone K ⟶ LTop.{u})
    (hLim : IsLimitDiagram (q ≫ LTop.{u}.ι))
    (hDetect : ∀ (Z : SmallQuasicategory.{u + 1}),
      IsInfinityTopos.{u, u + 1} Z.1 →
      ∀ f : Z.1 ⟶ (catInfinity.vertexEquiv
          (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ LTop.{u}.ι))).1,
      (∀ k : K _⦋0⦌,
        IsLTopMorphism.{u} (f ≫
          eqToHom (congrArg (fun v ↦ (catInfinity.vertexEquiv v).1) (by
            rw [delta_yonedaEquiv, leftConeEdge, ← Category.assoc, ← Category.assoc,
              stdSimplex_δ_one_joinStdIso_inv]
            congr 1
            rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]; rfl :
            SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ LTop.{u}.ι) =
              (largeCatInfinity.{u}).δ (1 : Fin 2)
                (SSet.yonedaEquiv (leftConeEdge (q ≫ LTop.{u}.ι) k)))) ≫
          catInfinityEdgeFunctor (SSet.yonedaEquiv (leftConeEdge (q ≫ LTop.{u}.ι) k)))) →
      IsLTopMorphism.{u} f) :
    IsLimitDiagram q := by
  apply isLimitDiagram_of_subcomplex_edgeDetection isVertexEdgeDetermined_LTop q hLim
  intro z e he₁ he₀ hComp
  rw [mem_LTop_edge_iff]
  have hSrc : (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e) =
      LTop.{u}.ι.app (op ⦋0⦌) z := by
    rw [delta_yonedaEquiv, he₁, Equiv.apply_symm_apply]
  have hTgt : (largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e) =
      SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ LTop.{u}.ι) := by
    rw [delta_yonedaEquiv, he₀]
  have hZ : IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e))).1 := by
    rw [hSrc]
    exact (mem_LTop_vertex_iff _).1 z.property
  have hA : IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e))).1 := by
    rw [hTgt]
    have hMem : SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ LTop.{u}.ι) ∈
        LTop.{u}.obj (op ⦋0⦌) := by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q)).property
    exact (mem_LTop_vertex_iff _).1 hMem
  refine ⟨hZ, hA, ?_⟩
  let Z := catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e))
  let A := catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ LTop.{u}.ι))
  have hTgtEq : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e)) = A :=
    congrArg catInfinity.vertexEquiv hTgt
  let f : Z.1 ⟶ A.1 := catInfinityEdgeFunctor (SSet.yonedaEquiv e) ≫ eqToHom (congrArg Subtype.val hTgtEq)
  apply isLTopMorphism_of_eqToHom_right (congrArg Subtype.val hTgtEq)
  apply hDetect Z hZ f
  intro k
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := hComp k
  have hLong : IsLTopMorphism.{u} (catInfinityEdgeFunctor (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ))) :=
    ((mem_LTop_edge_iff _).1 hσ₁).2.2
  have hConeSrc : (largeCatInfinity.{u}).δ (1 : Fin 2)
      (SSet.yonedaEquiv (leftConeEdge (q ≫ LTop.{u}.ι) k)) =
      SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ LTop.{u}.ι) := by
    rw [delta_yonedaEquiv, leftConeEdge, ← Category.assoc, ← Category.assoc,
      stdSimplex_δ_one_joinStdIso_inv]
    congr 1
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]; rfl
  let B := catInfinity.vertexEquiv
    ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv (leftConeEdge (q ≫ LTop.{u}.ι) k)))
  have hConeSrcEq : catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv (leftConeEdge (q ≫ LTop.{u}.ι) k))) = A :=
    congrArg catInfinity.vertexEquiv hConeSrc
  let g : A.1 ⟶ B.1 := eqToHom (congrArg Subtype.val hConeSrcEq.symm) ≫
    catInfinityEdgeFunctor (SSet.yonedaEquiv (leftConeEdge (q ≫ LTop.{u}.ι) k))
  have hLongSrc : (largeCatInfinity.{u}).δ (1 : Fin 2)
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) =
      (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e) := by
    rw [delta_yonedaEquiv, delta_yonedaEquiv, ← Category.assoc, ← hσ₂, ← Category.assoc]
    congr 1; congr 1; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl
  have hLongTgt : (largeCatInfinity.{u}).δ (0 : Fin 2)
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) =
      (largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv (leftConeEdge (q ≫ LTop.{u}.ι) k)) := by
    rw [delta_yonedaEquiv, delta_yonedaEquiv, ← Category.assoc, ← hσ₀, ← Category.assoc]
    congr 1
  have hLS : catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ))) = Z :=
    congrArg catInfinity.vertexEquiv hLongSrc
  have hLT : catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ))) = B :=
    congrArg catInfinity.vertexEquiv hLongTgt
  let h : Z.1 ⟶ B.1 := eqToHom (congrArg Subtype.val hLS.symm) ≫
    catInfinityEdgeFunctor (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) ≫
    eqToHom (congrArg Subtype.val hLT)
  have hHom : AreHomotopic h (f ≫ g) := by
    apply areHomotopic_catInfinity_twoSimplex σ
    · rw [hσ₂]
      have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := Z) (C₁' := A) rfl rfl
        (SSet.yonedaEquiv e) rfl hTgtEq
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv e).symm.trans hEq.symm
    · rw [hσ₀]
      have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := A) (C₁' := B) rfl rfl
        (SSet.yonedaEquiv (leftConeEdge (q ≫ LTop.{u}.ι) k)) hConeSrcEq rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans hEq.symm
    · have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := Z) (C₁' := B) rfl rfl
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) hLS hLT
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans hEq.symm
  let : B.1.Quasicategory := B.2
  have hLTopH : IsLTopMorphism.{u} h :=
    isLTopMorphism_of_eqToHom_both (congrArg Subtype.val hLS.symm) (congrArg Subtype.val hLT) hLong
  exact (isLTopMorphism_iff_of_areHomotopic hHom).1 hLTopH

end

end HigherToposTheory
