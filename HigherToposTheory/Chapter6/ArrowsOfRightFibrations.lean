module

public import HigherToposTheory.Chapter2.CartesianMorphisms
public import HigherToposTheory.Chapter6.SquareShapeComparison

import HigherToposTheory.Chapter3.CartesianExponentials
import LeanFormalizations.Quasicategories.CylinderMappingFiber
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.RightHornTerminalPrism

/-!
# Pullback squares in right fibrations

Let `p : E ⟶ X` be a right fibration over an ∞-category `X`. An arrow of `E` is determined, up to a
contractible choice, by its target and its image in `X`: the map
```
  Fun(Δ¹, E) ⟶ Fun(Δ¹, X) ×_X E
```
is a trivial Kan fibration (`IsRightFibration.trivialKanFibrations_arrows`). If `X` has pullbacks,
it follows that a square in `E` is a pullback square if and only if its image in `X` is one
(`IsRightFibration.isPullbackSquare_comp_iff`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open LeanFormalizations.Quasicategories (arrowEndpoint arrowEndpoint_postcomp
  boundaryOneOfVertices boundaryOneOfVertices_face
  exists_edge_of_homotopyCategory_hom pointCotensorNatIso pointCotensorNatIso_hom_app
  rightFibrations_iff_terminalEndpointComparison)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The restriction of arrows to the vertex `1` is the target, under the identification of
`Fun(Δ⁰, X)` with `X`. -/
private theorem pre_terminalVertex (X : SSet.{u}) :
    (pre (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X =
      arrowEndpoint X 1 ≫ pointCotensorNatIso.inv.app X := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (ihom (Δ[1] : SSet.{u})).obj X ⟶ Δ[0]) ≫
      stdSimplex.δ (0 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [SSet.const_comp]
    congr 1
  have h' := comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 1) (𝟙 ((ihom (Δ[1] : SSet.{u})).obj X))
  rw [Category.id_comp, ← h] at h'
  have key : (pre (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X ≫
      pointCotensorNatIso.hom.app X = arrowEndpoint X 1 := by
    refine Eq.trans ?_ h'.symm
    rw [pointCotensorNatIso_hom_app]
    apply Eq.trans (b := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      Δ[0] ◁ (pre (stdSimplex.δ (0 : Fin 2))).app X ≫ (ihom.ev Δ[0]).app X)
    · rw [CartesianMonoidalCategory.lift_whiskerLeft_assoc, ← Category.assoc,
        CartesianMonoidalCategory.comp_lift, Category.id_comp, Category.comp_id, SSet.comp_const]
    · rw [id_tensor_pre_app_comp_ev, CartesianMonoidalCategory.lift_whiskerRight_assoc]
      rfl
  rw [← key, Category.assoc, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

/-- For a right fibration `p : E ⟶ X`, the map `Fun(Δ¹, E) ⟶ Fun(Δ¹, X) ×_X E` that sends an arrow
of `E` to its image in `X` and its target is a trivial Kan fibration. -/
theorem IsRightFibration.trivialKanFibrations_arrows {E X : SSet.{u}} {p : E ⟶ X}
    (hp : IsRightFibration p) :
    trivialKanFibrations (pullback.lift ((ihom (Δ[1] : SSet.{u})).map p) (arrowEndpoint E 1)
      (arrowEndpoint_postcomp 1 p) :
        (ihom (Δ[1] : SSet.{u})).obj E ⟶ pullback (arrowEndpoint X 1) p) := by
  let q : internalHom.PullbackObjObj (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) p :=
    { pt := pullback (arrowEndpoint X 1) p
      fst := pullback.snd _ _ ≫ pointCotensorNatIso.inv.app E
      snd := pullback.fst _ _
      isPullback := (IsPullback.of_hasPullback (arrowEndpoint X 1) p).flip.of_iso (Iso.refl _)
        (pointCotensorNatIso.app E).symm (Iso.refl _) (pointCotensorNatIso.app X).symm
        (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
        (pointCotensorNatIso.inv.naturality p)
        ((pre_terminalVertex X).symm.trans (Category.id_comp _).symm)
      π := pullback.lift ((ihom (Δ[1] : SSet.{u})).map p) (arrowEndpoint E 1)
        (arrowEndpoint_postcomp 1 p)
      π_fst := (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans (pre_terminalVertex E).symm)
      π_snd := pullback.lift_fst _ _ _ }
  change SSet.modelCategoryQuillen.I.rlp _
  rw [← SSet.rlp_monomorphisms]
  exact (rightFibrations_iff_terminalEndpointComparison p q).1
    ((isRightFibration_iff_rightFibrations p).1 hp)

/-! ### Pullback squares -/

private theorem rlp_of_trivialKanFibrations {V W : SSet.{u}} {r : V ⟶ W}
    (hr : trivialKanFibrations r) : (MorphismProperty.monomorphisms SSet.{u}).rlp r := by
  rwa [SSet.rlp_monomorphisms]

private theorem isCartesianEdge_of_trivialKanFibrations {V W : SSet.{u}} {r : V ⟶ W}
    (hr : trivialKanFibrations r) (e : (Δ[1] : SSet.{u}) ⟶ V) : IsCartesianEdge r e := by
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn]
  intro n a b sq _
  have := (rlp_of_trivialKanFibrations hr) (horn _ (Fin.last (0 + n + 2))).ι
    (MorphismProperty.monomorphisms.infer_property _)
  infer_instance

private theorem exists_edge_lift {V W : SSet.{u}} {r : V ⟶ W} (hr : trivialKanFibrations r)
    (v w : (Δ[0] : SSet.{u}) ⟶ V) (b : (Δ[1] : SSet.{u}) ⟶ W) (h₁ : stdSimplex.δ 1 ≫ b = v ≫ r)
    (h₀ : stdSimplex.δ 0 ≫ b = w ≫ r) :
    ∃ l : (Δ[1] : SSet.{u}) ⟶ V, stdSimplex.δ 1 ≫ l = v ∧ stdSimplex.δ 0 ≫ l = w ∧ l ≫ r = b := by
  let a := boundaryOneOfVertices (SSet.yonedaEquiv v) (SSet.yonedaEquiv w)
  have ha₀ : SSet.boundary.ι 0 ≫ a = w := boundaryOneOfVertices_face v w 0
  have ha₁ : SSet.boundary.ι 1 ≫ a = v := boundaryOneOfVertices_face v w 1
  have sq : CommSq a (boundary 1).ι r b := ⟨by
    apply SSet.boundary.hom_ext
    intro i
    fin_cases i
    · change SSet.boundary.ι 0 ≫ a ≫ r = SSet.boundary.ι 0 ≫ (boundary 1).ι ≫ b
      rw [reassoc_of% ha₀, SSet.boundary.ι_ι_assoc, h₀]
    · change SSet.boundary.ι 1 ≫ a ≫ r = SSet.boundary.ι 1 ≫ (boundary 1).ι ≫ b
      rw [reassoc_of% ha₁, SSet.boundary.ι_ι_assoc, h₁]⟩
  obtain ⟨l⟩ := ((hr _ (SSet.modelCategoryQuillen.boundary_ι_mem_I 1)).sq_hasLift sq).exists_lift
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [← SSet.boundary.ι_ι, Category.assoc, l.fac_left, ha₁]
  · rw [← SSet.boundary.ι_ι, Category.assoc, l.fac_left, ha₀]

private theorem exists_edge_lift_of_target {V W : SSet.{u}} {r : V ⟶ W}
    (hr : trivialKanFibrations r) (w : (Δ[0] : SSet.{u}) ⟶ V) (b : (Δ[1] : SSet.{u}) ⟶ W)
    (h₀ : stdSimplex.δ 0 ≫ b = w ≫ r) :
    ∃ l : (Δ[1] : SSet.{u}) ⟶ V, stdSimplex.δ 0 ≫ l = w ∧ l ≫ r = b := by
  have sq : CommSq w (stdSimplex.δ (0 : Fin 2)) r b := ⟨h₀.symm⟩
  obtain ⟨l⟩ := (((rlp_of_trivialKanFibrations hr) (stdSimplex.δ (0 : Fin 2))
    (MorphismProperty.monomorphisms.infer_property _)).sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_left, l.fac_right⟩

variable {E X : SSet.{u}} {p : E ⟶ X}

/-- For a right fibration `p : E ⟶ X`, an arrow `k` of `X` whose target is `p(y)` lifts to an arrow
of `E` with target `y`. -/
theorem IsRightFibration.exists_arrow (hp : IsRightFibration p)
    (k : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) (y : E _⦋0⦌)
    (h : (arrowEndpoint X 1).app (op ⦋0⦌) k = p.app (op ⦋0⦌) y) :
    ∃ w : ((ihom (Δ[1] : SSet.{u})).obj E) _⦋0⦌,
      ((ihom (Δ[1] : SSet.{u})).map p).app (op ⦋0⦌) w = k ∧
        (arrowEndpoint E 1).app (op ⦋0⦌) w = y := by
  let b : (Δ[0] : SSet.{u}) ⟶ pullback (arrowEndpoint X 1) p :=
    pullback.lift (SSet.yonedaEquiv.symm k) (SSet.yonedaEquiv.symm y) (by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h])
  have : Mono ((⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι) := inferInstance
  have sq : CommSq (Subcomplex.isInitialBot.to ((ihom (Δ[1] : SSet.{u})).obj E))
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (pullback.lift ((ihom (Δ[1] : SSet.{u})).map p) (arrowEndpoint E 1)
        (arrowEndpoint_postcomp 1 p)) b := ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  obtain ⟨l⟩ := (((rlp_of_trivialKanFibrations hp.trivialKanFibrations_arrows) _
    (MorphismProperty.monomorphisms.infer_property
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι)).sq_hasLift sq).exists_lift
  obtain ⟨w, hw⟩ := SSet.yonedaEquiv.symm.surjective l.l
  have hl := l.fac_right
  rw [← hw] at hl
  refine ⟨w, SSet.yonedaEquiv.symm.injective ?_, SSet.yonedaEquiv.symm.injective ?_⟩
  · have h := congrArg (· ≫ pullback.fst _ _) hl
    simp only [Category.assoc, pullback.lift_fst, b] at h
    exact (SSet.yonedaEquiv_symm_comp _ _).symm.trans h
  · have h := congrArg (· ≫ pullback.snd _ _) hl
    simp only [Category.assoc, pullback.lift_snd, b] at h
    exact (SSet.yonedaEquiv_symm_comp _ _).symm.trans h

/-- For a right fibration `p : E ⟶ X`, an edge between two arrows of `E` can be prescribed by its
image in `Fun(Δ¹, X)` and the edge between the targets, if these are compatible. -/
theorem IsRightFibration.exists_arrow_edge (hp : IsRightFibration p)
    {v w : ((ihom (Δ[1] : SSet.{u})).obj E) _⦋0⦌}
    (β : Edge (((ihom (Δ[1] : SSet.{u})).map p).app (op ⦋0⦌) v)
      (((ihom (Δ[1] : SSet.{u})).map p).app (op ⦋0⦌) w))
    (γ : Edge ((arrowEndpoint E 1).app (op ⦋0⦌) v) ((arrowEndpoint E 1).app (op ⦋0⦌) w))
    (h : (β.map (arrowEndpoint X 1)).edge = (γ.map p).edge) :
    ∃ e : Edge v w, e.map ((ihom (Δ[1] : SSet.{u})).map p) = β ∧
      e.map (arrowEndpoint E 1) = γ := by
  obtain ⟨l, h₁, h₀, hl⟩ := exists_edge_lift hp.trivialKanFibrations_arrows
    (SSet.yonedaEquiv.symm v) (SSet.yonedaEquiv.symm w)
    (pullback.lift (SSet.yonedaEquiv.symm β.edge) (SSet.yonedaEquiv.symm γ.edge) (by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      exact congrArg _ h))
    (by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst]
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp, β.src_eq]
      · simp only [Category.assoc, pullback.lift_snd]
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp, γ.src_eq])
    (by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst]
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp, β.tgt_eq]
      · simp only [Category.assoc, pullback.lift_snd]
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp, γ.tgt_eq])
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective l
  rw [stdSimplex.δ_comp_yonedaEquiv_symm] at h₀ h₁
  refine ⟨Edge.mk s (SSet.yonedaEquiv.symm.injective h₁) (SSet.yonedaEquiv.symm.injective h₀),
    Edge.ext (SSet.yonedaEquiv.symm.injective ?_), Edge.ext (SSet.yonedaEquiv.symm.injective ?_)⟩
  · have h := congrArg (· ≫ pullback.fst _ _) hl
    simp only [Category.assoc, pullback.lift_fst] at h
    exact (SSet.yonedaEquiv_symm_comp _ _).symm.trans h
  · have h := congrArg (· ≫ pullback.snd _ _) hl
    simp only [Category.assoc, pullback.lift_snd] at h
    exact (SSet.yonedaEquiv_symm_comp _ _).symm.trans h

/-- Let `p : E ⟶ X` be a right fibration and let `w` be an arrow of `E`. An edge of `Fun(Δ¹, X)`
into the image of `w` lifts to an edge of `Fun(Δ¹, E)` into `w`, and the edge `γ` between the
targets can be prescribed. -/
theorem IsRightFibration.exists_arrow_edge_over (hp : IsRightFibration p)
    {k : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌} {w : ((ihom (Δ[1] : SSet.{u})).obj E) _⦋0⦌}
    (β : Edge k (((ihom (Δ[1] : SSet.{u})).map p).app (op ⦋0⦌) w)) {y : E _⦋0⦌}
    (γ : Edge y ((arrowEndpoint E 1).app (op ⦋0⦌) w))
    (h : (β.map (arrowEndpoint X 1)).edge = (γ.map p).edge) :
    ∃ (v : ((ihom (Δ[1] : SSet.{u})).obj E) _⦋0⦌) (e : Edge v w),
      (e.map ((ihom (Δ[1] : SSet.{u})).map p)).edge = β.edge ∧
      (e.map (arrowEndpoint E 1)).edge = γ.edge := by
  obtain ⟨l, h₀, hl⟩ := exists_edge_lift_of_target hp.trivialKanFibrations_arrows
    (SSet.yonedaEquiv.symm w)
    (pullback.lift (SSet.yonedaEquiv.symm β.edge) (SSet.yonedaEquiv.symm γ.edge) (by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      exact congrArg _ h))
    (by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst]
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp, β.tgt_eq]
      · simp only [Category.assoc, pullback.lift_snd]
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp, γ.tgt_eq])
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective l
  rw [stdSimplex.δ_comp_yonedaEquiv_symm] at h₀
  refine ⟨_, Edge.mk s rfl (SSet.yonedaEquiv.symm.injective h₀),
    SSet.yonedaEquiv.symm.injective ?_, SSet.yonedaEquiv.symm.injective ?_⟩
  · have h := congrArg (· ≫ pullback.fst _ _) hl
    simp only [Category.assoc, pullback.lift_fst] at h
    exact (SSet.yonedaEquiv_symm_comp _ _).symm.trans h
  · have h := congrArg (· ≫ pullback.snd _ _) hl
    simp only [Category.assoc, pullback.lift_snd] at h
    exact (SSet.yonedaEquiv_symm_comp _ _).symm.trans h

private theorem eqToHom_comp_homMk {S : SSet.{u}} {x x' z : S _⦋0⦌} (a : Edge x z) (b : Edge x' z)
    (h : a.edge = b.edge) (h' : HomotopyCategory.mk x = HomotopyCategory.mk x') :
    eqToHom h' ≫ homMk b = homMk a := by
  obtain rfl : x = x' := a.src_eq.symm.trans ((congrArg (S.δ 1) h).trans b.src_eq)
  rw [Edge.ext h, eqToHom_refl, Category.id_comp]

/-- A square in the source of a right fibration is a pullback square if its image is one. -/
private theorem isCartesianEdge_arrows_of_comp (hp : IsRightFibration p)
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj E)
    (he : IsCartesianEdge (arrowEndpoint X 1) (e ≫ (ihom (Δ[1] : SSet.{u})).map p)) :
    IsCartesianEdge (arrowEndpoint E 1) e := by
  let r := pullback.lift ((ihom (Δ[1] : SSet.{u})).map p) (arrowEndpoint E 1)
    (arrowEndpoint_postcomp 1 p)
  have h : IsCartesianEdge (pullback.snd (arrowEndpoint X 1) p) (e ≫ r) :=
    isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ (by
      rwa [Category.assoc, pullback.lift_fst])
  have h' := isCartesianEdge_comp r _ e
    (isCartesianEdge_of_trivialKanFibrations hp.trivialKanFibrations_arrows e) h
  rwa [pullback.lift_snd] at h'

variable [E.Quasicategory] [X.Quasicategory]

/-- Let `p : E ⟶ X` be a right fibration, where `X` has pullbacks. An edge of `Fun(Δ¹, E)` is
Cartesian for the target evaluation if and only if its image in `Fun(Δ¹, X)` is. -/
theorem IsRightFibration.cartesianMorphisms_arrows_iff (hp : IsRightFibration p)
    (hX : IsCartesianFibration (arrowEndpoint X 1))
    {v w : ((ihom (Δ[1] : SSet.{u})).obj E).HomotopyCategory} (φ : v ⟶ w) :
    cartesianMorphisms (arrowEndpoint X 1)
        ((mapHomotopyCategory ((ihom (Δ[1] : SSet.{u})).map p)).map φ) ↔
      cartesianMorphisms (arrowEndpoint E 1) φ := by
  have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  have : InnerFibration (arrowEndpoint E 1) := arrowTarget_innerFibration
  induction v using HomotopyCategory.rec with | mk v => ?_
  induction w using HomotopyCategory.rec with | mk w => ?_
  obtain ⟨e, rfl⟩ : ∃ e : Edge v w, homMk e = φ := exists_edge_of_homotopyCategory_hom φ
  have reflect {v' : ((ihom (Δ[1] : SSet.{u})).obj E) _⦋0⦌} (e' : Edge v' w)
      (h : cartesianMorphisms (arrowEndpoint X 1)
        (homMk (e'.map ((ihom (Δ[1] : SSet.{u})).map p)))) :
      cartesianMorphisms (arrowEndpoint E 1) (homMk e') := by
    rw [cartesianMorphisms_homMk_iff] at h ⊢
    exact isCartesianEdge_arrows_of_comp hp _ (by rwa [SSet.yonedaEquiv_symm_comp])
  refine ⟨reflect e, fun he ↦ ?_⟩
  have ht : (arrowEndpoint X 1).app (op ⦋0⦌) (((ihom (Δ[1] : SSet.{u})).map p).app (op ⦋0⦌) w) =
      p.app (op ⦋0⦌) ((arrowEndpoint E 1).app (op ⦋0⦌) w) :=
    ConcreteCategory.congr_hom (congr_app (arrowEndpoint_postcomp 1 p) (op ⦋0⦌)) w
  let a := (e.map (arrowEndpoint E 1)).map p
  obtain ⟨k, β, -, hβt, hκ⟩ := hX.exists_cartesian_edge
    (Edge.mk a.edge a.src_eq (a.tgt_eq.trans ht.symm))
  obtain ⟨v', e', he'β, he't⟩ := hp.exists_arrow_edge_over β (e.map (arrowEndpoint E 1)) hβt
  have hβ : cartesianMorphisms (arrowEndpoint X 1)
      (homMk (e'.map ((ihom (Δ[1] : SSet.{u})).map p))) := by
    rw [cartesianMorphisms_homMk_iff] at hκ ⊢
    rwa [he'β]
  have hv : (arrowEndpoint E 1).app (op ⦋0⦌) v' = (arrowEndpoint E 1).app (op ⦋0⦌) v := by
    rw [← (e'.map (arrowEndpoint E 1)).src_eq, he't, Edge.src_eq]
  obtain ⟨φ, hφ, hφt⟩ := he.exists_factorization (homMk e')
    (eqToHom (congrArg HomotopyCategory.mk hv))
    (eqToHom_comp_homMk (e'.map (arrowEndpoint E 1)) (e.map (arrowEndpoint E 1)) he't _)
  have : IsIso φ := by
    refine (isIso_iff_cartesianMorphisms (p := arrowEndpoint E 1) φ).2
      ⟨(cartesianMorphisms_comp_iff he).1 (hφ ▸ reflect e' hβ), ?_⟩
    rw [hφt]
    exact (eqToIso (congrArg HomotopyCategory.mk hv)).isIso_hom
  let P := mapHomotopyCategory ((ihom (Δ[1] : SSet.{u})).map p)
  have h : P.map φ ≫ P.map (homMk e) = P.map (homMk e') := by rw [← P.map_comp, hφ]
  exact (cartesianMorphisms_isIso_comp_iff (p := arrowEndpoint X 1) (P.map φ) _).1 (h ▸ hβ)

/-- **Pullback squares in a right fibration.** Let `p : E ⟶ X` be a right fibration, where `X` has
pullbacks. A square in `E` is a pullback square if and only if its image in `X` is one. -/
theorem IsRightFibration.isPullbackSquare_comp_iff (hp : IsRightFibration p)
    (hX : IsCartesianFibration (arrowEndpoint X 1)) (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E) :
    IsPullbackSquare (s ≫ p) ↔ IsPullbackSquare s := by
  have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  have : InnerFibration (arrowEndpoint E 1) := arrowTarget_innerFibration
  obtain ⟨F, rfl⟩ : ∃ F, uncurry F = s := ⟨curry s, uncurry_curry s⟩
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective F
  let e := Edge.mk' x
  have h := hp.cartesianMorphisms_arrows_iff hX (homMk e)
  rw [← uncurry_natural_right, ← isCartesianEdge_arrowTarget_iff_isPullbackSquare,
    ← isCartesianEdge_arrowTarget_iff_isPullbackSquare, SSet.yonedaEquiv_symm_comp]
  exact (cartesianMorphisms_homMk_iff (e.map ((ihom (Δ[1] : SSet.{u})).map p))).symm.trans
    (h.trans (cartesianMorphisms_homMk_iff e))

end

end HigherToposTheory
