module

public import HigherToposTheory.Chapter2.CartesianMorphisms
public import HigherToposTheory.Chapter6.SquareShapeComparison

import HigherToposTheory.Chapter3.CartesianExponentials
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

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
  exists_edge_of_homotopyCategory_hom rightAnodyneExtensions_cartesianPushoutProduct
  rightAnodyneExtensions_terminalEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The restriction to `T × {1}` of the homotopy corresponding to a family `a` of arrows is the
family of targets. -/
private theorem whiskerLeft_endpoint_uncurry {T E : SSet.{u}}
    (a : T ⟶ (ihom (Δ[1] : SSet.{u})).obj E) :
    T ◁ (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ (β_ T Δ[1]).hom ≫ uncurry a =
      fst T Δ[0] ≫ a ≫ arrowEndpoint E 1 := by
  change _ = fst T Δ[0] ≫ a ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) E
  rw [comp_evalAtVertex, ← Category.assoc, ← Category.assoc]
  congr 1
  have h : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    apply SSet.yonedaEquiv.injective
    ext i
    fin_cases i
    rfl
  apply CartesianMonoidalCategory.hom_ext <;> simp [h, SSet.comp_const]

/-- For a right fibration `p : E ⟶ X`, the map `Fun(Δ¹, E) ⟶ Fun(Δ¹, X) ×_X E` that sends an arrow
of `E` to its image in `X` and its target is a trivial Kan fibration. -/
theorem IsRightFibration.trivialKanFibrations_arrows {E X : SSet.{u}} {p : E ⟶ X}
    (hp : IsRightFibration p) :
    trivialKanFibrations (pullback.lift ((ihom (Δ[1] : SSet.{u})).map p) (arrowEndpoint E 1)
      (arrowEndpoint_postcomp 1 p) :
        (ihom (Δ[1] : SSet.{u})).obj E ⟶ pullback (arrowEndpoint X 1) p) := by
  change SSet.modelCategoryQuillen.I.rlp _
  rw [← SSet.rlp_monomorphisms]
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  have hk : a ≫ (ihom (Δ[1] : SSet.{u})).map p = i ≫ b ≫ pullback.fst _ _ := by
    rw [← sq.w_assoc, pullback.lift_fst]
  have hy : a ≫ arrowEndpoint E 1 = i ≫ b ≫ pullback.snd _ _ := by
    rw [← sq.w_assoc, pullback.lift_snd]
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i
    (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
  let top : P.pt ⟶ E := P.isPushout.desc (fst B Δ[0] ≫ b ≫ pullback.snd _ _)
    ((β_ A Δ[1]).hom ≫ uncurry a) (by
      change i ▷ Δ[0] ≫ fst B Δ[0] ≫ b ≫ pullback.snd _ _ =
        A ◁ stdSimplex.δ (0 : Fin 2) ≫ (β_ A Δ[1]).hom ≫ uncurry a
      rw [whiskerLeft_endpoint_uncurry, hy, CartesianMonoidalCategory.whiskerRight_fst_assoc])
  have hw : top ≫ p = P.ι ≫ (β_ B Δ[1]).hom ≫ uncurry (b ≫ pullback.fst _ _) := by
    apply P.isPushout.hom_ext
    · rw [P.isPushout.inl_desc_assoc, P.inl_ι_assoc]
      change _ = B ◁ stdSimplex.δ (0 : Fin 2) ≫ _
      rw [whiskerLeft_endpoint_uncurry]
      simp only [Category.assoc, pullback.condition]
    · rw [P.isPushout.inr_desc_assoc, P.inr_ι_assoc]
      change _ = i ▷ Δ[1] ≫ _
      rw [Category.assoc, ← uncurry_natural_right, hk, uncurry_natural_left,
        BraidedCategory.braiding_naturality_left_assoc]
  obtain ⟨l⟩ := ((rightAnodyneExtensions_cartesianPushoutProduct
    rightAnodyneExtensions_terminalEndpoint P p
      ((isRightFibration_iff_rightFibrations p).1 hp)).sq_hasLift ⟨hw⟩).exists_lift
  let m : B ⟶ (ihom (Δ[1] : SSet.{u})).obj E := curry ((β_ B Δ[1]).inv ≫ l.l)
  have hm : (β_ B Δ[1]).hom ≫ uncurry m = l.l := by
    rw [uncurry_curry, Iso.hom_inv_id_assoc]
  refine ⟨⟨⟨m, ?_, ?_⟩⟩⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, ← cancel_epi (β_ A Δ[1]).hom,
      ← BraidedCategory.braiding_naturality_left_assoc, hm]
    have h := congrArg (P.inr ≫ ·) l.fac_left
    rw [P.inr_ι_assoc, P.isPushout.inr_desc] at h
    exact h
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_natural_right, ← cancel_epi (β_ B Δ[1]).hom, reassoc_of% hm]
      exact l.fac_right
    · rw [Category.assoc, pullback.lift_snd]
      have h := congrArg (P.inl ≫ ·) l.fac_left
      rw [P.inl_ι_assoc, P.isPushout.inl_desc] at h
      change B ◁ stdSimplex.δ (0 : Fin 2) ≫ l.l = _ at h
      rw [← hm, whiskerLeft_endpoint_uncurry] at h
      have h₁ : lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫ fst B Δ[0] = 𝟙 B :=
        CartesianMonoidalCategory.lift_fst _ _
      simpa only [reassoc_of% h₁] using
        congrArg (lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫ ·) h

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
