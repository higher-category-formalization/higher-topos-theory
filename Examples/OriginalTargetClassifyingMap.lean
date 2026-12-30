module

import HigherToposTheory.Chapter1.RealizedAdditiveCircle
import HigherToposTheory.Chapter5.OriginalTargetClassifyingMap
import Mathlib.GroupTheory.Perm.Fin

/-!
# Concrete witnesses for `OriginalTargetClassifyingMap`

These witnesses exercise the fixed singular classifying map `β : TopCat.toSSet.obj |X| ⟶ BG G`
and its singular-unit pullback `α = sSetTopAdj.unit.app X ≫ β : X ⟶ BG G` on three concrete
non-simply-connected targets:

1. **`simplicialCircle` (`S¹`)**: a finite, non-Kan simplicial set (not already replaced by its
   singular complex). We construct the pulled-back fixed classifier `α = η ≫ β`, verify that the
   generating circle edge represents a non-trivial loop endomorphism `γ ≠ 1` transported faithfully
   by `α`, and verify that `simplicialCover α` is a connected, simply-connected universal cover.
2. **`BG (Equiv.Perm (Fin 3))` (`BS₃`)**: a non-abelian connected Kan complex, verifying that
   `α = η ≫ β` faithfully transports non-commuting loops `γ₁ * γ₂ ≠ γ₂ * γ₁` with exact `π₁`
   recovery, induces a bijection on based homotopy-category endomorphisms, and produces a
   connected, simply-connected Kan universal cover `simplicialCover α`.
3. **Pullback compatibility for `f : simplicialCircle ⟶ BG (Multiplicative ℤ)`**: verifies that
   `f ≫ α` factors compatibly through the fixed singular classifier `β` on `TopCat.toSSet.obj |Bℤ|`
   both as `(f ≫ η) ≫ β` and via unit naturality as `η_{S¹} ≫ Sing(|f|) ≫ β`, together with the
   corresponding `coverNormalizedChainComplexMap` factorization and `coverChainComplexMap`
   quasi-isomorphism.
-/

open CategoryTheory CategoryTheory.Limits Opposite SSet Simplicial
open HigherToposTheory

namespace HigherToposTheory.Examples.OriginalTargetClassifyingMap

noncomputable section

/-- The unique vertex of the one-edge simplicial circle `simplicialCircle`. -/
private def circleVertex : simplicialCircle _⦋0⦌ :=
  SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ simplicialCircle_edge)

/-- The generating loop edge of `simplicialCircle` at `circleVertex`. -/
private def circleLoopEdge : simplicialCircle.Edge circleVertex circleVertex :=
  SSet.Edge.mk (SSet.yonedaEquiv simplicialCircle_edge)
    (SSet.stdSimplex.yonedaEquiv_δ_comp simplicialCircle_edge (1 : Fin 2)).symm
    ((SSet.stdSimplex.yonedaEquiv_δ_comp simplicialCircle_edge (0 : Fin 2)).symm.trans
      (congrArg SSet.yonedaEquiv (coequalizer.condition _ _)))

/-- The canonical winding-number-one map `simplicialCircle ⟶ BG (Multiplicative ℤ)` classifying
the generating loop. -/
private def circleToBGInt : simplicialCircle ⟶ BG (Multiplicative ℤ) :=
  coequalizer.desc (bgLoop (Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ))).map (by
    apply SSet.yonedaEquiv.injective
    exact Subsingleton.elim _ _)

private lemma circleToBGInt_edge_eval :
    (SSet.mapFundamentalGroupoid circleToBGInt ⋙
        (bgFundamentalGroupoidEquivSingleObj (Multiplicative ℤ)).functor).map
      (SSet.FundamentalGroupoid.homMk circleLoopEdge) =
    Multiplicative.ofAdd (1 : ℤ) := by
  change (bgFundamentalGroupoidEquivSingleObj (Multiplicative ℤ)).functor.map
      ((SSet.mapFundamentalGroupoid circleToBGInt).map
        (SSet.FundamentalGroupoid.homMk circleLoopEdge)) = _
  rw [SSet.mapFundamentalGroupoid_map_homMk, bgFundamentalGroupoidEquivSingleObj_functor_map_homMk]
  have hedge : (circleLoopEdge.map circleToBGInt).edge =
      (ComposableArrows.mk₁
        (X₀ := SingleObj.star (Multiplicative ℤ))
        (X₁ := SingleObj.star (Multiplicative ℤ))
        (Multiplicative.ofAdd (1 : ℤ)) : (BG (Multiplicative ℤ)) _⦋1⦌) := by
    change circleToBGInt.app (op ⦋1⦌) (SSet.yonedaEquiv simplicialCircle_edge) = _
    rw [← SSet.yonedaEquiv_comp]
    have hfac : simplicialCircle_edge ≫ circleToBGInt =
        (bgLoop (Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ))).map :=
      coequalizer.π_desc _ _
    rw [hfac, yonedaEquiv_bgLoop]
  have hb : circleToBGInt.app (op ⦋0⦌) circleVertex =
      nerveEquiv.symm (SingleObj.star (Multiplicative ℤ)) := Subsingleton.elim _ _
  have hnerve : ∀ {b : (BG (Multiplicative ℤ)) _⦋0⦌} (e : (BG (Multiplicative ℤ)).Edge b b),
      e.edge = (ComposableArrows.mk₁
        (X₀ := SingleObj.star (Multiplicative ℤ))
        (X₁ := SingleObj.star (Multiplicative ℤ))
        (Multiplicative.ofAdd (1 : ℤ)) : (BG (Multiplicative ℤ)) _⦋1⦌) →
      nerve.homEquiv e = Multiplicative.ofAdd (1 : ℤ) := by
    intro b e he
    have hb' : b = nerveEquiv.symm (SingleObj.star (Multiplicative ℤ)) := Subsingleton.elim _ _
    subst hb'
    have hEq : e = nerve.edgeMk (x := SingleObj.star (Multiplicative ℤ))
        (y := SingleObj.star (Multiplicative ℤ)) (Multiplicative.ofAdd (1 : ℤ)) :=
      SSet.Edge.ext he
    exact (congrArg nerve.homEquiv hEq).trans
      (nerve.homEquiv_edgeMk (x := SingleObj.star (Multiplicative ℤ))
        (y := SingleObj.star (Multiplicative ℤ)) (Multiplicative.ofAdd (1 : ℤ)))
  exact hnerve (circleLoopEdge.map circleToBGInt) hedge

private lemma circleLoopEnd_ne_one :
    End.of (SSet.FundamentalGroupoid.homMk circleLoopEdge) ≠ 1 := by
  intro h
  have hmap := congrArg
    ((SSet.mapFundamentalGroupoid circleToBGInt ⋙
      (bgFundamentalGroupoidEquivSingleObj (Multiplicative ℤ)).functor).mapEnd
      (SSet.FundamentalGroupoid.mk circleVertex)) h
  rw [map_one] at hmap
  have hval : (SingleObj.toEnd (Multiplicative ℤ)).symm
      ((SSet.mapFundamentalGroupoid circleToBGInt ⋙
        (bgFundamentalGroupoidEquivSingleObj (Multiplicative ℤ)).functor).mapEnd
        (SSet.FundamentalGroupoid.mk circleVertex)
        (End.of (SSet.FundamentalGroupoid.homMk circleLoopEdge))) = 1 := by
    rw [hmap, map_one]
  change (SSet.mapFundamentalGroupoid circleToBGInt ⋙
      (bgFundamentalGroupoidEquivSingleObj (Multiplicative ℤ)).functor).map
      (SSet.FundamentalGroupoid.homMk circleLoopEdge) = (1 : Multiplicative ℤ) at hval
  rw [circleToBGInt_edge_eval] at hval
  have h1 : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd hval
  omega

/-- Concrete witness 1 (non-Kan finite target `simplicialCircle`): the pulled-back fixed
classifier `α = η ≫ β` on the original simplicial circle `S¹` is non-trivial on the generating
circle loop, induces a bijection on based fundamental-groupoid endomorphisms and an equivalence
of fundamental groupoids, and classifies a connected, simply-connected universal cover. -/
theorem witness_simplicialCircle :
    letI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    letI : PathConnectedSpace |simplicialCircle| :=
      (TopCat.homeoOfIso realizedCircleIso).symm.pathConnectedSpace
    letI : simplicialCircle.IsPreconnected :=
      isPreconnected_of_pathConnectedSpace_realization simplicialCircle
    let β := singularClassifyingMapEnd simplicialCircle circleVertex
    let α := originalClassifyingMapEnd simplicialCircle circleVertex
    let γ : End (SSet.FundamentalGroupoid.mk circleVertex) :=
      End.of (SSet.FundamentalGroupoid.homMk circleLoopEdge)
    α = sSetTopAdj.unit.app simplicialCircle ≫ β ∧
      γ ≠ 1 ∧
      (SSet.mapFundamentalGroupoid α).mapEnd (SSet.FundamentalGroupoid.mk circleVertex) γ ≠ 1 ∧
      Function.Bijective
        ((SSet.mapFundamentalGroupoid α).mapEnd (SSet.FundamentalGroupoid.mk circleVertex)) ∧
      (SSet.mapFundamentalGroupoid α).IsEquivalence ∧
      (simplicialCover α).IsConnected ∧
      SimplyConnectedSpace (SSet.toTop.obj (simplicialCover α)) ∧
      SimplyConnectedSpace (SSet.toTop.obj (simplicialCover β)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have : PathConnectedSpace |simplicialCircle| :=
    (TopCat.homeoOfIso realizedCircleIso).symm.pathConnectedSpace
  have : simplicialCircle.IsPreconnected :=
    isPreconnected_of_pathConnectedSpace_realization simplicialCircle
  dsimp only
  let β := singularClassifyingMapEnd simplicialCircle circleVertex
  let α := originalClassifyingMapEnd simplicialCircle circleVertex
  let γ : End (SSet.FundamentalGroupoid.mk circleVertex) :=
    End.of (SSet.FundamentalGroupoid.homMk circleLoopEdge)
  have hbij : Function.Bijective
      ((SSet.mapFundamentalGroupoid α).mapEnd (SSet.FundamentalGroupoid.mk circleVertex)) :=
    bijective_mapEnd_pullbackSingularClassifier β circleVertex
  have himg_ne : (SSet.mapFundamentalGroupoid α).mapEnd
      (SSet.FundamentalGroupoid.mk circleVertex) γ ≠ 1 := by
    intro h
    apply circleLoopEnd_ne_one
    exact hbij.injective (h.trans (map_one _).symm)
  exact ⟨rfl, circleLoopEnd_ne_one, himg_ne, hbij, inferInstance,
    isConnected_simplicialCover_originalClassifyingMapEnd simplicialCircle circleVertex,
    simplyConnectedSpace_toTop_simplicialCover_originalClassifyingMapEnd
      simplicialCircle circleVertex,
    simplyConnectedSpace_toTop_simplicialCover_singular β circleVertex⟩

/-- Concrete witness 2 (non-abelian Kan complex `BG (Equiv.Perm (Fin 3))`): the pulled-back fixed
classifier `α = η ≫ β` on `BS₃` faithfully transports non-commuting loops `γ₁ * γ₂ ≠ γ₂ * γ₁`
with exact `π₁` recovery, induces a bijection on based homotopy-category endomorphisms, and
produces a connected, simply-connected Kan universal cover `simplicialCover α`. -/
theorem witness_nonabelian_s3 :
    let G := Equiv.Perm (Fin 3)
    let x₀ := bgBasepoint G
    let β : TopCat.toSSet.obj |BG G| ⟶ BG G :=
      singularClassifyingMapOfKanGroupIso (BG G) x₀ (bgPi1Equiv G)
    let α : BG G ⟶ BG G :=
      originalClassifyingMapOfKanGroupIso (BG G) x₀ (bgPi1Equiv G)
    let σ : G := Equiv.swap 0 1
    let τ : G := Equiv.swap 1 2
    let γ₁ : SimplicialHomotopyGroup (BG G) 1 x₀ := (bgPi1Equiv G).symm σ
    let γ₂ : SimplicialHomotopyGroup (BG G) 1 x₀ := (bgPi1Equiv G).symm τ
    α = sSetTopAdj.unit.app (BG G) ≫ β ∧
      γ₁ * γ₂ ≠ γ₂ * γ₁ ∧
      bgPi1Equiv G (SimplicialHomotopyGroup.mapMonoidHom (n := 0) α x₀
        (originalClassifyingMapOfKanGroupIso_basepoint (BG G) x₀ (bgPi1Equiv G)) (γ₁ * γ₂)) =
        σ * τ ∧
      bgPi1Equiv G (SimplicialHomotopyGroup.mapMonoidHom (n := 0) α x₀
        (originalClassifyingMapOfKanGroupIso_basepoint (BG G) x₀ (bgPi1Equiv G)) (γ₂ * γ₁)) =
        τ * σ ∧
      Function.Bijective ((SSet.mapHomotopyCategory α).map
        (X := SSet.HomotopyCategory.mk x₀) (Y := SSet.HomotopyCategory.mk x₀)) ∧
      (SSet.mapFundamentalGroupoid α).IsEquivalence ∧
      (simplicialCover α).KanComplex ∧
      (simplicialCover α).IsConnected ∧
      SimplyConnectedSpace (SSet.toTop.obj (simplicialCover α)) := by
  dsimp only
  let G := Equiv.Perm (Fin 3)
  let x₀ := bgBasepoint G
  let β : TopCat.toSSet.obj |BG G| ⟶ BG G :=
    singularClassifyingMapOfKanGroupIso (BG G) x₀ (bgPi1Equiv G)
  let α : BG G ⟶ BG G :=
    originalClassifyingMapOfKanGroupIso (BG G) x₀ (bgPi1Equiv G)
  let σ : G := Equiv.swap 0 1
  let τ : G := Equiv.swap 1 2
  let γ₁ : SimplicialHomotopyGroup (BG G) 1 x₀ := (bgPi1Equiv G).symm σ
  let γ₂ : SimplicialHomotopyGroup (BG G) 1 x₀ := (bgPi1Equiv G).symm τ
  have hnc : σ * τ ≠ τ * σ := by
    intro h
    have h0 := congrArg (fun p : G ↦ p 0) h
    have hL : (σ * τ) 0 = (1 : Fin 3) := by decide
    have hR : (τ * σ) 0 = (2 : Fin 3) := by decide
    rw [hL, hR] at h0
    exact (by decide : (1 : Fin 3) ≠ 2) h0
  have hγ_nc : γ₁ * γ₂ ≠ γ₂ * γ₁ := by
    intro h
    have hval := congrArg (bgPi1Equiv G) h
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at hval
    exact hnc hval
  have h12 : bgPi1Equiv G (SimplicialHomotopyGroup.mapMonoidHom (n := 0) α x₀
      (originalClassifyingMapOfKanGroupIso_basepoint (BG G) x₀ (bgPi1Equiv G)) (γ₁ * γ₂)) =
      σ * τ := by
    rw [bgPi1Equiv_mapMonoidHom_originalClassifyingMapOfKanGroupIso, map_mul,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  have h21 : bgPi1Equiv G (SimplicialHomotopyGroup.mapMonoidHom (n := 0) α x₀
      (originalClassifyingMapOfKanGroupIso_basepoint (BG G) x₀ (bgPi1Equiv G)) (γ₂ * γ₁)) =
      τ * σ := by
    rw [bgPi1Equiv_mapMonoidHom_originalClassifyingMapOfKanGroupIso, map_mul,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  have hkan := (connectedThinHomotopyCategory_simplicialCover_pullbackSingularClassifier β x₀).1
  exact ⟨rfl, hγ_nc, h12, h21,
    bijective_mapHomotopyCategory_originalClassifyingMapOfKanGroupIso (BG G) x₀ (bgPi1Equiv G),
    inferInstance, hkan,
    isConnected_simplicialCover_originalClassifyingMapOfKanGroupIso (BG G) x₀ (bgPi1Equiv G),
    simplyConnectedSpace_toTop_simplicialCover_originalClassifyingMapOfKanGroupIso
      (BG G) x₀ (bgPi1Equiv G)⟩

/-- Concrete witness 3 (pullback compatibility for a moving finite map
`f : simplicialCircle ⟶ BG (Multiplicative ℤ)`): the pulled-back classifier `f ≫ α` factors
compatibly through the fixed singular classifier `β` on `TopCat.toSSet.obj |Bℤ|` both directly
via `η` and naturally via `Sing(|f|)`, induces the corresponding `coverNormalizedChainComplexMap`
factorization and `coverChainComplexMap` quasi-isomorphism, and transports the circle loop
non-trivially. -/
theorem witness_int_pullback_factorization :
    let G := Multiplicative ℤ
    let x₀ := bgBasepoint G
    let β : TopCat.toSSet.obj |BG G| ⟶ BG G :=
      singularClassifyingMapOfKanGroupIso (BG G) x₀ (bgPi1Equiv G)
    let α : BG G ⟶ BG G :=
      originalClassifyingMapOfKanGroupIso (BG G) x₀ (bgPi1Equiv G)
    let f : simplicialCircle ⟶ BG G := circleToBGInt
    f ≫ α = (f ≫ sSetTopAdj.unit.app (BG G)) ≫ β ∧
      f ≫ α =
        sSetTopAdj.unit.app simplicialCircle ≫ TopCat.toSSet.map (SSet.toTop.map f) ≫ β ∧
      coverNormalizedChainComplexMap (f ≫ sSetTopAdj.unit.app (BG G)) β =
        coverNormalizedChainComplexMap f α ≫
          coverNormalizedChainComplexMap (sSetTopAdj.unit.app (BG G)) β ∧
      QuasiIso (coverChainComplexMap (S := BG G) (T := TopCat.toSSet.obj |BG G|)
        (sSetTopAdj.unit.app (BG G)) β) ∧
      (SSet.mapFundamentalGroupoid (f ≫ α)).mapEnd (SSet.FundamentalGroupoid.mk circleVertex)
        (End.of (SSet.FundamentalGroupoid.homMk circleLoopEdge)) ≠ 1 ∧
      SimplyConnectedSpace (SSet.toTop.obj (simplicialCover α)) := by
  dsimp only
  let G := Multiplicative ℤ
  let x₀ := bgBasepoint G
  let β : TopCat.toSSet.obj |BG G| ⟶ BG G :=
    singularClassifyingMapOfKanGroupIso (BG G) x₀ (bgPi1Equiv G)
  let α : BG G ⟶ BG G :=
    originalClassifyingMapOfKanGroupIso (BG G) x₀ (bgPi1Equiv G)
  let f : simplicialCircle ⟶ BG G := circleToBGInt
  have hloop_ne :
      (SSet.mapFundamentalGroupoid (f ≫ α)).mapEnd (SSet.FundamentalGroupoid.mk circleVertex)
        (End.of (SSet.FundamentalGroupoid.homMk circleLoopEdge)) ≠ 1 := by
    intro h
    have hcomp :
        (SSet.mapFundamentalGroupoid (f ≫ α)).mapEnd (SSet.FundamentalGroupoid.mk circleVertex)
          (End.of (SSet.FundamentalGroupoid.homMk circleLoopEdge)) =
        (SSet.mapFundamentalGroupoid α).mapEnd
          (SSet.FundamentalGroupoid.mk (f.app (op ⦋0⦌) circleVertex))
          ((SSet.mapFundamentalGroupoid f).mapEnd (SSet.FundamentalGroupoid.mk circleVertex)
            (End.of (SSet.FundamentalGroupoid.homMk circleLoopEdge))) := by
      apply End.ext
      have hc := Functor.congr_hom (mapFundamentalGroupoid_comp_eq f α)
        (SSet.FundamentalGroupoid.homMk circleLoopEdge)
      change (SSet.mapFundamentalGroupoid (f ≫ α)).map _ =
        eqToHom rfl ≫ (SSet.mapFundamentalGroupoid α).map ((SSet.mapFundamentalGroupoid f).map _) ≫
          eqToHom rfl at hc
      rw [eqToHom_refl, Category.id_comp, Category.comp_id] at hc
      exact hc
    rw [hcomp] at h
    have hbij : Function.Bijective ((SSet.mapFundamentalGroupoid α).mapEnd
        (SSet.FundamentalGroupoid.mk (f.app (op ⦋0⦌) circleVertex))) :=
      bijective_mapEnd_pullbackSingularClassifier β (f.app (op ⦋0⦌) circleVertex)
    have hf1 : (SSet.mapFundamentalGroupoid f).mapEnd (SSet.FundamentalGroupoid.mk circleVertex)
        (End.of (SSet.FundamentalGroupoid.homMk circleLoopEdge)) = 1 :=
      hbij.injective (h.trans (map_one _).symm)
    have hval := congrArg ((bgFundamentalGroupoidEquivSingleObj G).functor.mapEnd
      (SSet.FundamentalGroupoid.mk (f.app (op ⦋0⦌) circleVertex))) hf1
    rw [map_one] at hval
    have h1 : (SingleObj.toEnd G).symm
        ((bgFundamentalGroupoidEquivSingleObj G).functor.mapEnd
          (SSet.FundamentalGroupoid.mk (f.app (op ⦋0⦌) circleVertex))
          ((SSet.mapFundamentalGroupoid f).mapEnd (SSet.FundamentalGroupoid.mk circleVertex)
            (End.of (SSet.FundamentalGroupoid.homMk circleLoopEdge)))) = 1 := by
      rw [hval, map_one]
    change (SSet.mapFundamentalGroupoid circleToBGInt ⋙
        (bgFundamentalGroupoidEquivSingleObj (Multiplicative ℤ)).functor).map
        (SSet.FundamentalGroupoid.homMk circleLoopEdge) = (1 : Multiplicative ℤ) at h1
    rw [circleToBGInt_edge_eval] at h1
    have hz : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd h1
    omega
  exact ⟨comp_pullbackSingularClassifier f β,
    comp_pullbackSingularClassifier_eq_singularUnit_comp f β,
    coverNormalizedChainComplexMap_pullbackSingularClassifier_comp f β,
    quasiIso_coverChainComplexMap_singularUnit β,
    hloop_ne,
    simplyConnectedSpace_toTop_simplicialCover_originalClassifyingMapOfKanGroupIso
      (BG G) x₀ (bgPi1Equiv G)⟩

end

end HigherToposTheory.Examples.OriginalTargetClassifyingMap
