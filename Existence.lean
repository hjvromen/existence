/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen

# Existence — Root Import File

Importing this file (`import Existence`) brings in every module of the project.

-/

-- Infrastructure
import Existence.Infrastructure.ModalLogic
import Existence.Infrastructure.ModalProver
import Existence.Infrastructure.FirstOrderModalLogic
import Existence.Infrastructure.HistoricalUtils

-- Main entry point
import Existence.Main

-- Tutorial
import Existence.Tutorial

-- Variants
import Existence.Variants.AndersonVariant
import Existence.Variants.Anderson1990
import Existence.Variants.AnselmVariant
import Existence.Variants.DescartesMaydole
import Existence.Variants.DescartesVariant
import Existence.Variants.FittingExtensional
import Existence.Variants.GoedelVariant
import Existence.Variants.HartshorneVariant
import Existence.Variants.LeibnizQuodEns
import Existence.Variants.LeibnizVariant
import Existence.Variants.MalcolmVariant
import Existence.Variants.MaydoleVariant
import Existence.Variants.MaydoleMPA
import Existence.Variants.PlantingaVariant
import Existence.Variants.Pruss2012Variant
import Existence.Variants.PrussVariant
import Existence.Variants.ScottVariant
import Existence.Variants.SpinozaVariant

-- Analysis
import Existence.Analysis.AdditionalObjections
import Existence.Analysis.AdditionalResults
import Existence.Analysis.BenzmullerScottAnalysis
import Existence.Analysis.ConstructiveAnalysis
import Existence.Analysis.ClassicalStrength
import Existence.Analysis.NoConstructiveProof
import Existence.Analysis.HistoricalComparison
import Existence.Analysis.IndependenceResults
import Existence.Analysis.ModalProverBenchmark
import Existence.Analysis.ModalStrength
import Existence.Analysis.OppyParody
import Existence.Analysis.SobelHajekObjections
import Existence.Analysis.UltrafilterResults
import Existence.Analysis.CategoryTheoreticPerspective
import Existence.Analysis.FittingIntensionalLogic
import Existence.Analysis.ShallowSafety
import Existence.Analysis.ModalCosmologicalArguments
import Existence.Analysis.Separations
import Existence.Analysis.FrameClassification
import Existence.Analysis.FrameCharacterisation
import Existence.Analysis.FrameExclusions
import Existence.Analysis.FrameClassificationExt
import Existence.Analysis.InvariantTranslations
import Existence.Analysis.DefinableTranslations
import Existence.Analysis.HenkinSemantics
import Existence.Analysis.HenkinCountermodels
import Existence.Analysis.HenkinTiers
import Existence.Analysis.HenkinDescartesFrames
import Existence.Analysis.HenkinTranslations
