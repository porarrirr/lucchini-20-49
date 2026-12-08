module

public import Lucchini.Research.G0CertificateEval

@[expose] public section

namespace Lucchini.G0CertificateWords

open G0CertificateEval

def badWords : Array Word := #[
  [(1,false),(2,false),(2,false),(0,false),(2,false),(1,false),(1,false),(0,false),(1,false),(2,false),(2,false),(1,false),(1,false)],
  [(1,false),(2,false),(2,false),(1,false),(0,false),(1,false),(1,false),(2,false),(0,false),(2,false),(2,false),(1,false),(1,false)],
  [(2,false),(2,false),(1,false),(0,false),(1,false),(1,false),(2,false),(0,false),(2,false),(2,false),(0,false)],
  [(2,false),(0,false),(1,false),(2,false),(1,false),(1,false),(0,false),(2,false),(2,false),(0,false),(1,false),(1,false)],
  [(2,false),(2,false),(0,false),(2,false),(1,false),(1,false),(0,false),(1,false),(2,false),(0,false),(2,false)],
  [(1,false),(2,false),(1,false),(2,false),(2,false),(1,false),(2,false),(2,false)],
  [(1,false),(1,false),(0,false),(2,false),(2,false),(1,false),(2,false),(2,false),(1,false),(2,false),(0,false)],
  [(1,false),(2,false),(1,false),(2,false),(0,false),(2,false),(0,false),(1,false),(0,false),(2,false),(2,false)],
  [(2,false),(1,false),(2,false),(2,false),(1,false),(2,false),(0,false),(2,false),(1,false),(1,false),(0,false)],
  [(0,false),(2,false),(1,false),(2,false),(2,false),(1,false),(2,false),(2,false),(0,false),(1,false),(1,false)],
  [(1,false),(1,false),(2,false),(2,false),(0,false),(1,false),(2,false),(0,false),(2,false),(1,false),(0,false),(2,false)],
  [(1,false),(2,false),(0,false),(1,false),(0,false),(2,false),(2,false),(1,false),(2,false),(0,false),(2,false)],
  [(1,false),(2,false),(0,false),(2,false),(1,false),(2,false),(0,false),(1,false),(2,false),(0,false),(2,false),(2,false)],
  [(2,false),(2,false),(0,false),(1,false),(0,false),(2,false),(0,false),(2,false),(1,false),(2,false),(1,false)],
  [(2,false),(2,false),(1,false),(0,false),(2,false),(2,false),(1,false),(0,false),(2,false),(0,false),(1,false)],
  [(1,false),(1,false),(2,false),(1,false),(0,false),(2,false),(2,false),(1,false),(2,false),(2,false),(0,false),(1,false)],
  [(1,false),(2,false),(1,false),(0,false),(2,false),(1,false),(2,false),(2,false),(2,false),(0,false),(1,false),(2,false)],
  [(1,false),(2,false),(1,false),(0,false),(2,false),(2,false),(1,false),(0,false),(2,false),(2,false),(0,false)],
  [(1,false),(2,false),(2,false),(1,false),(2,false),(0,false),(1,false),(2,false),(2,false),(0,false),(2,false),(0,false)],
  [(1,false),(1,false),(0,false),(2,false),(2,false),(1,false),(0,false),(2,false),(0,false),(2,false),(1,false),(2,false)],
  [(2,false),(0,false),(2,false),(1,false),(2,false),(0,false),(2,false),(1,false),(2,false),(1,false),(0,false)]
]

def relatorWords : Array Word := #[
  [(1,false),(1,false),(1,false)],
  [(2,false),(2,false),(2,false),(2,false),(2,false)],
  [(1,false),(2,true),(1,false),(2,true)],
  [(0,false),(0,false)],
  [(0,true),(1,false),(0,true),(1,true),(0,false),(1,false),(0,false),(1,true)],
  [(0,true),(2,false),(0,true),(2,true),(0,false),(2,false),(0,false),(2,true)],
  [(0,true),(2,true),(0,true),(2,false),(0,false),(2,true),(0,false),(2,false)],
  [(0,true),(1,false),(2,false),(0,true),(2,true),(1,true),(0,false),(1,false),(2,false),(0,false),(2,true),(1,true)],
  [(0,true),(1,false),(2,true),(0,true),(2,false),(1,true),(0,false),(1,false),(2,true),(0,false),(2,false),(1,true)],
  [(0,true),(2,false),(2,false),(0,true),(2,true),(2,true),(0,false),(2,false),(2,false),(0,false),(2,true),(2,true)],
  [(0,true),(1,false),(2,false),(2,false),(0,true),(2,true),(2,true),(1,true),(0,false),(1,false),(2,false),(2,false),(0,false),(2,true),(2,true),(1,true)],
  [(1,false),(0,true),(1,true),(2,false),(0,true),(2,true),(1,false),(0,false),(1,true),(2,false),(0,false),(2,true)],
  [(1,false),(0,true),(1,true),(2,true),(0,true),(2,false),(1,false),(0,false),(1,true),(2,true),(0,false),(2,false)],
  [(1,false),(0,true),(1,true),(1,false),(2,false),(0,true),(2,true),(1,true),(1,false),(0,false),(1,true),(1,false),(2,false),(0,false),(2,true),(1,true)],
  [(1,false),(0,true),(1,true),(1,false),(2,true),(0,true),(2,false),(1,true),(1,false),(0,false),(1,true),(1,false),(2,true),(0,false),(2,false),(1,true)],
  [(1,false),(0,true),(1,true),(2,false),(2,false),(0,true),(2,true),(2,true),(1,false),(0,false),(1,true),(2,false),(2,false),(0,false),(2,true),(2,true)],
  [(1,false),(0,true),(1,true),(1,false),(2,false),(2,false),(0,true),(2,true),(2,true),(1,true),(1,false),(0,false),(1,true),(1,false),(2,false),(2,false),(0,false),(2,true),(2,true),(1,true)],
  [(2,false),(0,true),(2,true),(2,true),(0,true),(2,false),(2,false),(0,false),(2,true),(2,true),(0,false),(2,false)],
  [(2,false),(0,true),(2,true),(1,false),(2,false),(0,true),(2,true),(1,true),(2,false),(0,false),(2,true),(1,false),(2,false),(0,false),(2,true),(1,true)],
  [(2,false),(0,true),(2,true),(1,false),(2,true),(0,true),(2,false),(1,true),(2,false),(0,false),(2,true),(1,false),(2,true),(0,false),(2,false),(1,true)],
  [(2,false),(0,true),(2,true),(2,false),(2,false),(0,true),(2,true),(2,true),(2,false),(0,false),(2,true),(2,false),(2,false),(0,false),(2,true),(2,true)],
  [(2,false),(0,true),(2,true),(1,false),(2,false),(2,false),(0,true),(2,true),(2,true),(1,true),(2,false),(0,false),(2,true),(1,false),(2,false),(2,false),(0,false),(2,true),(2,true),(1,true)],
  [(2,true),(0,true),(2,false),(1,false),(2,false),(0,true),(2,true),(1,true),(2,true),(0,false),(2,false),(1,false),(2,false),(0,false),(2,true),(1,true)],
  [(2,true),(0,true),(2,false),(1,false),(2,true),(0,true),(2,false),(1,true),(2,true),(0,false),(2,false),(1,false),(2,true),(0,false),(2,false),(1,true)],
  [(2,true),(0,true),(2,false),(2,false),(2,false),(0,true),(2,true),(2,true),(2,true),(0,false),(2,false),(2,false),(2,false),(0,false),(2,true),(2,true)],
  [(2,true),(0,true),(2,false),(1,false),(2,false),(2,false),(0,true),(2,true),(2,true),(1,true),(2,true),(0,false),(2,false),(1,false),(2,false),(2,false),(0,false),(2,true),(2,true),(1,true)],
  [(1,false),(2,false),(0,true),(2,true),(1,true),(1,false),(2,true),(0,true),(2,false),(1,true),(1,false),(2,false),(0,false),(2,true),(1,true),(1,false),(2,true),(0,false),(2,false),(1,true)],
  [(1,false),(2,false),(0,true),(2,true),(1,true),(2,false),(2,false),(0,true),(2,true),(2,true),(1,false),(2,false),(0,false),(2,true),(1,true),(2,false),(2,false),(0,false),(2,true),(2,true)],
  [(1,false),(2,false),(0,true),(2,true),(1,true),(1,false),(2,false),(2,false),(0,true),(2,true),(2,true),(1,true),(1,false),(2,false),(0,false),(2,true),(1,true),(1,false),(2,false),(2,false),(0,false),(2,true),(2,true),(1,true)],
  [(1,false),(2,true),(0,true),(2,false),(1,true),(2,false),(2,false),(0,true),(2,true),(2,true),(1,false),(2,true),(0,false),(2,false),(1,true),(2,false),(2,false),(0,false),(2,true),(2,true)],
  [(1,false),(2,true),(0,true),(2,false),(1,true),(1,false),(2,false),(2,false),(0,true),(2,true),(2,true),(1,true),(1,false),(2,true),(0,false),(2,false),(1,true),(1,false),(2,false),(2,false),(0,false),(2,true),(2,true),(1,true)],
  [(2,false),(2,false),(0,true),(2,true),(2,true),(1,false),(2,false),(2,false),(0,true),(2,true),(2,true),(1,true),(2,false),(2,false),(0,false),(2,true),(2,true),(1,false),(2,false),(2,false),(0,false),(2,true),(2,true),(1,true)],
  [(1,false),(0,false),(1,true),(1,false),(0,true),(1,true)],
  [(1,false),(1,false),(0,false),(1,true),(1,true),(1,false),(0,true),(1,true),(0,true)],
  [(1,false),(2,false),(0,false),(2,true),(1,true),(1,false),(2,false),(0,true),(2,true),(1,true)],
  [(1,false),(2,true),(0,false),(2,false),(1,true),(1,false),(2,true),(0,true),(2,false),(1,true)],
  [(1,false),(1,false),(2,false),(0,false),(2,true),(1,true),(1,true),(1,false),(2,false),(0,true),(2,true),(1,true),(2,false),(0,true),(2,true)],
  [(1,false),(1,false),(2,true),(0,false),(2,false),(1,true),(1,true),(1,false),(2,true),(0,true),(2,false),(1,true),(2,true),(0,true),(2,false)],
  [(1,false),(2,false),(2,false),(0,false),(2,true),(2,true),(1,true),(1,false),(2,false),(2,false),(0,true),(2,true),(2,true),(1,true)],
  [(1,false),(1,false),(2,false),(2,false),(0,false),(2,true),(2,true),(1,true),(1,true),(1,false),(2,false),(2,false),(0,true),(2,true),(2,true),(1,true),(2,false),(2,false),(0,true),(2,true),(2,true)],
  [(2,false),(0,false),(2,true),(2,false),(0,true),(2,true)],
  [(2,false),(1,false),(0,false),(1,true),(2,true),(1,false),(2,true),(0,true),(2,false),(1,true),(2,false),(0,true),(2,true)],
  [(2,false),(2,false),(0,false),(2,true),(2,true),(2,false),(2,false),(0,true),(2,true),(2,true)],
  [(2,false),(2,true),(0,false),(2,false),(2,true),(0,true)],
  [(2,false),(1,false),(2,false),(0,false),(2,true),(1,true),(2,true),(2,false),(2,false),(0,true),(2,true),(2,true),(1,false),(0,true),(1,true)],
  [(2,false),(1,false),(2,true),(0,false),(2,false),(1,true),(2,true),(1,false),(2,false),(2,false),(0,true),(2,true),(2,true),(1,true),(1,false),(2,true),(0,true),(2,false),(1,true),(1,false),(2,false),(0,true),(2,true),(1,true),(1,false),(0,true),(1,true),(0,true)],
  [(2,false),(2,false),(2,false),(0,false),(2,true),(2,true),(2,true),(2,false),(2,false),(0,true),(2,true),(2,true),(2,true),(0,true),(2,false),(2,false),(0,true),(2,true),(0,true)],
  [(2,false),(1,false),(2,false),(2,false),(0,false),(2,true),(2,true),(1,true),(2,true),(2,false),(2,false),(0,true),(2,true),(2,true),(1,false),(2,false),(0,true),(2,true),(1,true),(2,true),(0,true),(2,false),(2,false),(0,true),(2,true),(0,true)]
]

def relatorCoeff : Array Nat := #[
  0,55383383089,2164260864,48115770,208953365018,96914451962,114439814650,259242235354,78832529592,43431107904,238565163866,272230035632,70681728338,86793931586,105274989506,116534240306,30677699528,62360800600,73714991762,271236899874,136086859234,92906657106,78443959250,75897684498,173779394008,247301715122,16673229640,95573499936,128138419010,230342116306,24989145944,208197222914,0,248193441611,0,0,131477040131,69213205445,0,270185812676,0,15586196849,0,0,52566920227,96052851351,173499556704,116455867158
]

end Lucchini.G0CertificateWords
